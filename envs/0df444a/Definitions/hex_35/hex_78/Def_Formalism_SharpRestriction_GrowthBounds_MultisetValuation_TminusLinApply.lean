-- Prove2me | Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:09:40.486606+00:00
-- url     : https://prove2.me/theorems/357878e2-1f63-487f-8487-42d99928b86c
-- title:
--   Tminus Lin Apply
-- statement:
--   Definitions and structural lemmas for Tminus Lin Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TminusLinApply.lean

import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_50.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_ne_zero
import Theorems.hex_de.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_ne_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
section PlacesLevel
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf)
theorem edges_fin (v : Fin P.nV) (i : ℕ) (L : Submodule (P.W v) (Fin (P.m + 1) → P.Qq v)) :
    {L'' : Submodule (P.W v) (Fin (P.m + 1) → P.Qq v) | IsEdge p (P.n' v) i ⟨L'', L⟩}.Finite := by
  apply Formalism.MainNotions.G.LatticeSystems.ef_edges_finite_gen
  apply Nat.finite_of_card_ne_zero
  rw [(P.setting v).res_card]
  exact pow_ne_zero _ (P.setting v).prime.ne_zero
def EE (v : Fin P.nV) (i : ℕ) (L : Submodule (P.W v) (Fin (P.m + 1) → P.Qq v)) :
    Finset (Submodule (P.W v) (Fin (P.m + 1) → P.Qq v)) :=
  (edges_fin P v i L).toFinset
theorem Tminus_eq (v : Fin P.nV) (i : ℕ) (F : P.Tup → P.Xsp) (L : P.Tup) :
    P.Tminus v i F L = ∑ L'' ∈ EE P v i (L v), F (Function.update L v L'') :=
  finsum_mem_eq_finite_toFinset_sum _ (edges_fin P v i (L v))
def TminusLin (v : Fin P.nV) (i : ℕ) : (P.Tup → P.Xsp) →ₗ[Kf] (P.Tup → P.Xsp) where
  toFun := P.Tminus v i
  map_add' F F' := by
    funext L
    rw [Pi.add_apply, Tminus_eq, Tminus_eq, Tminus_eq, ← Finset.sum_add_distrib]
    rfl
  map_smul' c F := by
    funext L
    rw [RingHom.id_apply, Pi.smul_apply, Tminus_eq, Tminus_eq, Finset.smul_sum]
    rfl
end PlacesLevel
section SysLevel
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
def TmLin (v : X.Pl) (i j : ℕ) : X.Fm j →ₗ[X.G.Kf] X.Fm j where
  toFun := X.Tm v i j
  map_add' F F' := by
    funext c
    exact (TminusLin (X.Pj j) (X.vJ j v) i).map_add (F c) (F' c)
  map_smul' a F := by
    funext c
    exact (TminusLin (X.Pj j) (X.vJ j v) i).map_smul a (F c)
def TtLin (v : X.Pl) (i j : ℕ) : X.Fm j →ₗ[X.G.Kf] X.Fm j :=
  if i = 0 then LinearMap.id else ((p : X.G.Kf) ^ (Nprime (X.G.P.lam0 v) (X.w v) j i)) • TmLin X v i j
def TtuLin (v : X.Pl) (u : ℕ → X.G.Kf) (i j : ℕ) : X.Fm j →ₗ[X.G.Kf] X.Fm j :=
  ((∏ l ∈ Icc 1 j, u l) ^ (-(i : ℤ))) • TtLin X v i j
def ZopLin (v : X.Pl) (u m : ℕ → X.G.Kf) (j : ℕ) : X.Fm j →ₗ[X.G.Kf] X.Fm j :=
  ∑ l ∈ range (X.G.P.r + 1), ((-1 : X.G.Kf) ^ l * X.cl v m j l) • TtuLin X v u (X.G.P.r - l) j
def ecalLin (v : X.Pl) (i j : ℕ) : X.Fm j →ₗ[X.G.Kf] X.Fm j :=
  ((p : X.G.Kf) ^ (-(((X.G.P.n' v / 2 : ℕ) : ℤ) * i * ((NN X.G.P.m X.t j : ℤ) - i)))) • TmLin X v i j
def yvLin (v : X.Pl) : X.Fm 0 →ₗ[X.G.Kf] X.Fm 0 := ((p : X.G.Kf) ^ X.G.P.ArV v) • TmLin X v X.G.P.r 0
end SysLevel
end Formalism.MainNotions.FormalGroupSystem.Pf


