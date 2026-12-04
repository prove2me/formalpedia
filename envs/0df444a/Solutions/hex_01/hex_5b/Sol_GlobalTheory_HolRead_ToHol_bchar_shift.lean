-- Prove2me | solution 1 for GlobalTheory.HolRead.ToHol.bchar_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:18:09.495487+00:00
-- url     : https://prove2.me/submissions/b2cf3075-30b2-44e8-b64f-46ec3fb0a045

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_60.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicFormFrameExpansionStatement
import Definitions.hex_eb.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedSectionInSpanOfGapStatement
import Definitions.hex_ba.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicExpansionInDictionaryStatement
import Definitions.hex_61.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterExpansionWeightCompat
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolRead GlobalTheory.HolRead.ToHol
namespace GlobalTheory.HolRead.ToHol
theorem _root_.solution {E : Type} [Field E] {Ψ : Finset (E →+* ℂ)} {r : ℕ} (la : ReciprocityTheory.ChartRestriction.G.FD.Wt Ψ r) (e : Ψ → ℤ)
    (b : Frame Ψ r) (hb : b ∈ Bor Ψ r) :
    bchar la b = bchar (fun τ i => la τ i - e τ) b * ∏ τ, (mat b τ).det ^ e τ := by
  unfold bchar
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  have hd : (mat b τ).det = ∏ i, b τ i i :=
    det_of_upperTriangular (M := mat b τ) fun a c h => (hb τ).2 a c h
  have hne : ∀ i, b τ i i ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.1 (fun h => (hb τ).1 (hd.trans h)) i (Finset.mem_univ _)
  rw [hd, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_add₀ (hne i), sub_add_cancel]
end GlobalTheory.HolRead.ToHol
