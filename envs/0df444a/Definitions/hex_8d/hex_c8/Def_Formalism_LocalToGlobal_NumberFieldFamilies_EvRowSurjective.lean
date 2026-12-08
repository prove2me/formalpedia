-- Prove2me | Definitions.hex_8d.hex_c8.Def_Formalism_LocalToGlobal_NumberFieldFamilies_EvRowSurjective
-- name    : Formalism_LocalToGlobal_NumberFieldFamilies_EvRowSurjective
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T02:51:11.681703+00:00
-- url     : https://prove2.me/theorems/8dc82fdd-af96-5129-8ae5-d08500f2befa
-- title:
--   Ev Row Surjective
-- statement:
--   Definitions and structural lemmas for Ev Row Surjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/EvRowSurjective.lean

import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_83.hex_8c.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_LevelOperatorFixesImage
import Definitions.hex_f0.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecPerFF
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_e4.hex_4c.Thm_Formalism_L2_Col_invariantSubspace_coords_X
import Theorems.hex_3d.hex_b3.Thm_Formalism_L2_Col_mtildeKOk
import Theorems.hex_d1.hex_75.Thm_Formalism_L2_DIV_image_idempotent_spec
import Theorems.hex_cb.hex_f5.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_basis
import Theorems.hex_03.hex_68.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_fam
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_aa.hex_b7.Thm_Formalism_MainNotions_GL3Columns_IsRatU_inv
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.DIV
open Formalism.BasicNotions Formalism.L2.Col Formalism.L2.Indef Formalism.DivisionValues Formalism.L2.G.ServJoint
open scoped ComplexOrder
section Row
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (h : (mtildeKGSD W Ch sel mu).Ok) (Xg : Finset (Formalism.L2.Col.G0 X.E Pr.vGs R.r → X.K)) (P : LevFam X.E X.K R.r Pr.vGs)
def evRow0 : (Fin (V0C W Ch sel mu h Xg P).d → X.K) →ₗ[X.K] (mtildeKGSD W Ch sel mu).EqFun :=
  ((mtildeKGSD W Ch sel mu).coordOf h (mtildeKGSD W Ch sel mu).outSec).symm.toLinearMap ∘ₗ (V0C W Ch sel mu h Xg P).E.mulVecLin
theorem evRow0_mem (x : Fin (V0C W Ch sel mu h Xg P).d → X.K) : evRow0 W Ch sel mu h Xg P x ∈ V0X W Ch sel mu Xg P := by
  have hx : (V0C W Ch sel mu h Xg P).E.mulVecLin x ∈
      (V0X W Ch sel mu Xg P).map ((mtildeKGSD W Ch sel mu).coordOf h (mtildeKGSD W Ch sel mu).outSec).toLinearMap := by
    rw [invariantSubspace_coords_X]
    exact ⟨x, rfl⟩
  obtain ⟨φ, hφ, e⟩ := hx
  have : evRow0 W Ch sel mu h Xg P x = φ := by
    show ((mtildeKGSD W Ch sel mu).coordOf h (mtildeKGSD W Ch sel mu).outSec).symm ((V0C W Ch sel mu h Xg P).E.mulVecLin x) = φ
    rw [← e]
    exact LinearEquiv.symm_apply_apply _ φ
  rw [this]
  exact hφ
def evRow : (Fin (V0C W Ch sel mu h Xg P).d → X.K) →ₗ[X.K] V0X W Ch sel mu Xg P :=
  LinearMap.codRestrict _ (evRow0 W Ch sel mu h Xg P) (evRow0_mem W Ch sel mu h Xg P)
theorem evRow_coord (x : Fin (V0C W Ch sel mu h Xg P).d → X.K) :
    (mtildeKGSD W Ch sel mu).coordOf h (mtildeKGSD W Ch sel mu).outSec (evRow W Ch sel mu h Xg P x).1 =
      (V0C W Ch sel mu h Xg P).E.mulVec x := ((mtildeKGSD W Ch sel mu).coordOf h (mtildeKGSD W Ch sel mu).outSec).apply_symm_apply _
theorem evRow_injective : Function.Injective (evRow W Ch sel mu h Xg P) := by
  intro x y e
  have e1 : (V0C W Ch sel mu h Xg P).E.mulVec x = (V0C W Ch sel mu h Xg P).E.mulVec y := by
    rw [← evRow_coord, ← evRow_coord, e]
  exact (image_idempotent_spec X.K _ _).1 e1
theorem evRow_surjective : Function.Surjective (evRow W Ch sel mu h Xg P) := by
  intro φ
  have hx : (mtildeKGSD W Ch sel mu).coordOf h (mtildeKGSD W Ch sel mu).outSec φ.1 ∈
      LinearMap.range (V0C W Ch sel mu h Xg P).E.mulVecLin := by
    rw [← invariantSubspace_coords_X]
    exact ⟨φ.1, φ.2, rfl⟩
  obtain ⟨x, e⟩ := hx
  refine ⟨x, Subtype.ext ?_⟩
  apply ((mtildeKGSD W Ch sel mu).coordOf h (mtildeKGSD W Ch sel mu).outSec).injective
  rw [evRow_coord]
  exact e
def evRowE : (Fin (V0C W Ch sel mu h Xg P).d → X.K) ≃ₗ[X.K] V0X W Ch sel mu Xg P :=
  LinearEquiv.ofBijective (evRow W Ch sel mu h Xg P) ⟨evRow_injective W Ch sel mu h Xg P, evRow_surjective W Ch sel mu h Xg P⟩
end Row
section Fam
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (hX : X.Ok)
  (v0 : InfinitePlace X.K) (TU : Finset (Tup X.F X.E X.K S))
  (Xg : Finset (Formalism.L2.Col.G0 X.E Pr.vGs R.r → X.K)) (S0 : Set (HeightOneSpectrum (𝓞 X.E)))
  (xiVal : Tup X.F X.E X.K S → HeightOneSpectrum (𝓞 X.E) → X.Kˣ)
  (trIv : Fin R.m → (LevOffI ∅ Pr.vGs S0 × List ℕ → X.K) → LevOffI ∅ Pr.vGs S0 × List ℕ → X.K)
  (P : LevFam X.E X.K R.r Pr.vGs)
def evC (Zs : DefSub (colIn3 W Ch sel hX v0 TU Xg S0 xiVal trIv).fam3.amb3) (t : (colIn3 W Ch sel hX v0 TU Xg S0 xiVal trIv).fam3.base3.Tup) :
    (Fin (((colIn3 W Ch sel hX v0 TU Xg S0 xiVal trIv).side3 P.grp P.chr Zs).nV t) → X.K) →ₗ[X.K] V0X W Ch sel t.1 Xg P :=
  evRow W Ch sel t.1 (mtildeKOk W Ch sel t.1 hX) Xg P
variable (σ₀ : X.K →+* ℂ) (hM : (rowGSD W (rowTyG Ch P).inv).Ok)
  (rd : ∀ t : (colIn3 W Ch sel hX v0 TU Xg S0 xiVal trIv).fam3.base3.Tup,
    (Fin (((colIn3 W Ch sel hX v0 TU Xg S0 xiVal trIv).A.fam.R t).S.lvlDim ((colIn3 W Ch sel hX v0 TU Xg S0 xiVal trIv).A.fam.R t).r
      P.grp P.chr) → X.K) → Fin ((rowGSD W (rowTyG Ch P).inv).hDim hM) → ℂ)
  (T0 : (colIn3 W Ch sel hX v0 TU Xg S0 xiVal trIv).fam3.base3.Tup → Prop)
def EvReadAll : Prop :=
  ∀ (t : (colIn3 W Ch sel hX v0 TU Xg S0 xiVal trIv).fam3.base3.Tup) (_ : T0 t) (hQ : QE sel (t.1 : Chr X.F X.E X.K) = ∅)
    (y : Fin (((colIn3 W Ch sel hX v0 TU Xg S0 xiVal trIv).A.fam.R t).S.lvlDim ((colIn3 W Ch sel hX v0 TU Xg S0 xiVal trIv).A.fam.R t).r
      P.grp P.chr) → X.K),
    ∃ (F' : (mtildeKGSD W Ch sel t.1).EqFun) (hm : F'.1 ∈ (mtildeGSD W Ch sel t.1 P).EqFun),
      (mtildeKGSD W Ch sel t.1).res (mtildeKOk W Ch sel t.1 hX) F' =
        ((colIn3 W Ch sel hX v0 TU Xg S0 xiVal trIv).A.fam.R t).S.basis.equivFun.symm
          ((((colIn3 W Ch sel hX v0 TU Xg S0 xiVal trIv).A.fam.R t).S.cutE ((colIn3 W Ch sel hX v0 TU Xg S0 xiVal trIv).A.fam.R t).r
            (lvlIdem P.grp P.chr)).mulVec y) ∧
      rd t y = zOfRow W Ch sel t.1 hQ P σ₀ hM ⟨F'.1, hm⟩
def EvRead : Prop :=
  ∀ (Zs : DefSub (colIn3 W Ch sel hX v0 TU Xg S0 xiVal trIv).fam3.amb3)
    (t : (colIn3 W Ch sel hX v0 TU Xg S0 xiVal trIv).fam3.base3.Tup) (_ : T0 t) (hQ : QE sel (t.1 : Chr X.F X.E X.K) = ∅)
    (F : Fin (((colIn3 W Ch sel hX v0 TU Xg S0 xiVal trIv).side3 P.grp P.chr Zs).nV t) → X.K),
    ∃ hm : (evC W Ch sel hX v0 TU Xg S0 xiVal trIv P Zs t F).1.1 ∈ (mtildeGSD W Ch sel t.1 P).EqFun,
      rd t ((((colIn3 W Ch sel hX v0 TU Xg S0 xiVal trIv).A.fam.R t).S.lvlPr ((colIn3 W Ch sel hX v0 TU Xg S0 xiVal trIv).A.fam.R t).r
            P.grp P.chr *
          ((colIn3 W Ch sel hX v0 TU Xg S0 xiVal trIv).A.fam.R t).vE
            ((colIn3 W Ch sel hX v0 TU Xg S0 xiVal trIv).A.fam.lvl P.grp P.chr)).mulVec F) =
        zOfRow W Ch sel t.1 hQ P σ₀ hM ⟨_, hm⟩
end Fam
end Formalism.L2.DIV


