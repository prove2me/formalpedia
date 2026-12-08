-- Prove2me | solution 4 for GlobalTheory.TopSteps.ChiOne.coefH1_cl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:49:12.614673+00:00
-- url     : https://prove2.me/submissions/162fa418-bab3-404a-8aee-a50789f5de26

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_87.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusGenDegreeHomToZlStatement
import Definitions.hex_0e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClsEqHomModInertia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.ChiOne
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open ReciprocityTheory.Def (Z1 H1)
open GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleCharUnramified GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL]
    [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] (Γ : GalData G Qp LL O)
variable {X X' : Type} [AddCommGroup X] [Module O X] [AddCommGroup X'] [Module O X']
theorem solution {f : G → X} (hf : IsLcHom f) (φ : X →ₗ[O] X') :
    coefH1 (Γ.Wchi 1) Γ.χ₁ φ (cl Γ f hf) = cl Γ _ (hf.map φ) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold coefH1; try unfold Wchi; try unfold hf.map; first | rfl | ring | abel | norm_num | simp_all | grind)
