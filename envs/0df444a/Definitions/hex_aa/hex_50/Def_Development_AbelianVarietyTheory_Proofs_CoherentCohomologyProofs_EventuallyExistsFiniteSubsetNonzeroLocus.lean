-- Prove2me | Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
-- name    : Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T07:06:41.871711+00:00
-- url     : https://prove2.me/theorems/aa503d47-6d04-51a2-9650-1feb06ac0e45
-- title:
--   Eventually Exists Finite Subset Nonzero Locus
-- statement:
--   Definitions and structural lemmas for Eventually Exists Finite Subset Nonzero Locus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/EventuallyExistsFiniteSubsetNonzeroLocus.lean

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_cc.hex_05.Thm_GlobalTheory_Twist_isQuasicoherent_twist
import Theorems.hex_a4.hex_fc.Thm_P2M_GlobalTheory_FiniteCohTwists_of_shortExact__0a08babb436d
import Theorems.hex_62.hex_28.Thm_P2M_GlobalTheory_FiniteCoh_of_shortExact__42012e889211

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.QCoh GlobalTheory.Twist
open GlobalTheory.ThickeningDetermines (secIdeal exists_mem_chart associated_germ_sec)
universe v
namespace GlobalTheory
section IsMulBy
variable {X : Scheme.{0}} {L : LB X} {F G : X.Modules}
def IsMulBy (φ : G ⟶ F) (s : L.Sec) : Prop :=
  ∀ (i : L.ι) (V : X.Opens) (h : V ≤ L.U i), ∃ e : Γ(G, V) ≃ₗ[Γ(X, V)] Γ(F, V),
    ∀ t, φ.app V t = resG X h (s.f i) • e t
namespace IsMulBy
variable {φ : G ⟶ F} {s : L.Sec}
end IsMulBy
end IsMulBy
section Ideal
variable {X : Scheme.{0}} {L : LB X} {F G : X.Modules}
end Ideal
section Cut
variable {X : Scheme.{0}} {L : LB X} (F : X.Modules) (hL : L.IsLB) (s : L.Sec)
def cutHom : twistZ F L (-1) ⟶ F :=
  mulSecOfEq F (zofSec s) (neg_add_cancel 1) ≫ (twistZZeroIso F hL).inv
def cut : X.Modules := cokernel (cutHom F hL s)
def cutπ : F ⟶ cut F hL s := cokernel.π (cutHom F hL s)
instance epi_cutπ : Epi (cutπ F hL s) := inferInstanceAs (Epi (cokernel.π _))
instance isQuasicoherent_cut [F.IsQuasicoherent] : (cut F hL s).IsQuasicoherent :=
  have := isQuasicoherent_twist (F := F) (isLB_lbZPow hL (-1))
  isQuasicoherent_cokernel _
instance isFiniteQC_cut [IsFiniteQC F] : IsFiniteQC (cut F hL s) :=
  have := isQuasicoherent_twist (F := F) (isLB_lbZPow hL (-1))
  inferInstanceAs (IsFiniteQC (cokernel _))
def cutComplex : ShortComplex X.Modules :=
  .mk (cutHom F hL s) (cutπ F hL s) (cokernel.condition _)
theorem shortExact_cutComplex [h : Mono (cutHom F hL s)] : (cutComplex F hL s).ShortExact where
  exact := ShortComplex.exact_cokernel _
  mono_f := h
  epi_g := epi_cutπ F hL s
section Dim
variable [IsLocallyNoetherian X] [IsFiniteQC F] [Mono (cutHom F hL s)]
end Dim
section Inter
variable {k : Type v} [Field k] [Algebra k Γ(X, ⊤)] [Mono (cutHom F hL s)] {F}
  {d : ℕ} {P : Fin d → LB X}
theorem FiniteCohTwists.cut (h : FiniteCohTwists k F) : FiniteCohTwists k (cut F hL s) :=
  FiniteCohTwists.of_shortExact₃ (shortExact_cutComplex F hL s) (h.twist (isLB_lbZPow hL (-1))) h
end Inter
end Cut
section Exists
variable {X : Scheme.{0}} {L : LB X} {k : Type v} [Field k] [Infinite k] [Algebra k Γ(X, ⊤)]
variable [AlgebraicGeometry.IsNoetherian X] (F : X.Modules) [IsFiniteQC F]
end Exists
section Twists
open CechPic
variable {X : Scheme.{0}} {L M : LB X} [IsLocallyNoetherian X]
end Twists
end GlobalTheory


