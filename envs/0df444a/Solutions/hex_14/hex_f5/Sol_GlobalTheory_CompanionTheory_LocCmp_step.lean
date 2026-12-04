-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocCmp.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:20:50.91442+00:00
-- url     : https://prove2.me/submissions/22cfcea7-ace3-4c4f-8caa-b677c8eb0554

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ed.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMapStatement
import Definitions.hex_c3.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHBijOfRes
import Theorems.hex_db.hex_90.Thm_GlobalTheory_CompanionTheory_LocCmp_ses0
import Theorems.hex_b2.hex_80.Thm_GlobalTheory_CompanionTheory_LocCmp_comm_f
import Theorems.hex_a3.hex_56.Thm_GlobalTheory_CompanionTheory_LocCmp_comm_g
import Theorems.hex_2b.hex_27.Thm_GlobalTheory_CompanionTheory_LocCmp_upBij
import Theorems.hex_6a.hex_ca.Thm_CrystallineSemistableComparison_P_five
import Theorems.hex_63.hex_65.Thm_CrystallineSemistableComparison_P_ses_cochains
import Theorems.hex_53.hex_71.Thm_GlobalTheory_T_filtration_critical_comparison_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocCmp
variable {R : Type} [CommRing R] {C C' : Type 1} [Category.{0} C] [Category.{0} C']
  {Φ : PDF R C} {Φ' : PDF R C'} {c : IdF Φ'.A}
variable (m : QMor Φ Φ' c) {d : ℕ} {E : Frame Φ (d + 1)} {E' : Frame Φ' (d + 1)}
  {e : E.D ⟶ m.G.obj E'.D} (he : m.Fr E E' e) (Q : Poly Φ) (Q' : Poly Φ')
namespace GlobalTheory.CompanionTheory.LocCmp
theorem _root_.solution (b : ℤ → IdF Φ'.A) (h : ∀ r T, c.S T ≤ (b r).S T) (r : ℤ) (hQ : Q.Crit (fun _ => IdF.bot _) 0)
    (h1 : Q'.Crit b r) (h2 : Q'.Crit b (r - 1))
    (mb : ∀ j, Function.Bijective ((mid m (b r) (h r) he Q Q').pull j))
    (mc : ∀ j, Function.Bijective ((mid m (b (r - 1)) (h (r - 1)) he Q Q').pull j)) (j : ℕ) :
    Function.Bijective ((low m (b r) (h r) E E' e).pull j) := by
  obtain ⟨β₀, a1, a2, a3, a4⟩ := ses0 Q E hQ
  have hT : ∀ r, Q'.Crit (fun _ => IdF.top Φ'.A) r := fun r T b => ⟨fun _ _ => trivial, fun _ => trivial⟩
  obtain ⟨β', b1, b2, b3, b4⟩ := GlobalTheory.T.filtration_critical_comparison_map Q' E' (fun _ => IdF.top Φ'.A) b r (fun _ T x _ => trivial) (hT _) (hT _) h1 h2
  obtain ⟨i1, i2, i3⟩ := CrystallineSemistableComparison.P.ses_cochains (jW (E := E) Q (CH.modF Φ.A)) β₀ a1 a2 a3
  obtain ⟨k1, k2, k3⟩ := CrystallineSemistableComparison.P.ses_cochains (jW (E := E') Q' (sq (IdF.top Φ'.A) (b r))) β' b1 b2 b3
  have key := (CrystallineSemistableComparison.P.five _ _ i1 i2 i3 _ _ k1 k2 k3 (low m (b r) (h r) E E' e).hom (mid m (b r) (h r) he Q Q').hom
    (mid m (b (r - 1)) (h (r - 1)) he Q Q').hom
    (fun n x => funext fun s => comm_f m he Q Q' (b r) (h r) (s.obj (Fin.last n)) (x (s ⋙ Gpt m E E' e)))
    (fun n x => funext fun s => comm_g m he Q Q' (b r) (b (r - 1)) (h r) (h (r - 1)) β₀ a4 β' b4 (s.obj (Fin.last n)) (x (s ⋙ Gpt m E E' e)))
    (1 : R)).2.1 (fun n => (upBij _).2 (mb n)) (fun n => (upBij _).2 (mc n)) j
  rw [one_pow] at key
  exact (upBij _).1 key
end GlobalTheory.CompanionTheory.LocCmp
