-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RelKill.form_cons_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:07:19.806369+00:00
-- url     : https://prove2.me/submissions/2a71a0ee-8872-41b1-9c47-31ac367a9ceb

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_30.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormConsMul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT CrystallineSemistableComparison.Onto
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelKill
variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
namespace GlobalTheory.CompanionTheory.RelKill
theorem _root_.solution {a : ℕ} (g₀ u f : A) (v : Fin a → A) :
    form K g₀ (Fin.cons (u * f) v : Fin (a + 1) → A) =
      u • form K g₀ (Fin.cons f v : Fin (a + 1) → A) + f • form K g₀ (Fin.cons u v : Fin (a + 1) → A) := by
  have e : ∀ x : A, (fun k => KaehlerDifferential.D K A ((Fin.cons x v : Fin (a + 1) → A) k)) =
      (Fin.cons (KaehlerDifferential.D K A x) (fun k => KaehlerDifferential.D K A (v k)) : Fin (a + 1) → Ω[A⁄K]) := by
    intro x
    funext k
    refine Fin.cases ?_ (fun k => ?_) k <;> simp
  unfold form
  rw [e, e, e, Derivation.leibniz]
  have h1 := (exteriorPower.ιMulti A (a + 1) (M := Ω[A⁄K])).toMultilinearMap.cons_add
    (fun k => KaehlerDifferential.D K A (v k)) (u • KaehlerDifferential.D K A f) (f • KaehlerDifferential.D K A u)
  have h2 := (exteriorPower.ιMulti A (a + 1) (M := Ω[A⁄K])).toMultilinearMap.cons_smul
    (fun k => KaehlerDifferential.D K A (v k)) u (KaehlerDifferential.D K A f)
  have h3 := (exteriorPower.ιMulti A (a + 1) (M := Ω[A⁄K])).toMultilinearMap.cons_smul
    (fun k => KaehlerDifferential.D K A (v k)) f (KaehlerDifferential.D K A u)
  simp only [AlternatingMap.coe_multilinearMap] at h1 h2 h3
  rw [h1, h2, h3, smul_add, smul_comm g₀ u, smul_comm g₀ f]
end GlobalTheory.CompanionTheory.RelKill
