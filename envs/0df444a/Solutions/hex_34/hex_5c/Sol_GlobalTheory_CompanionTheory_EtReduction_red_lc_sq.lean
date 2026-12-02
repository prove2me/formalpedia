-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EtReduction.red_lc_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:07:49.504541+00:00
-- url     : https://prove2.me/submissions/715fd4d9-f0ce-491c-beff-afab23c46684

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowDivPowSucc
import Theorems.hex_71.hex_ab.Thm_GlobalTheory_CompanionTheory_EtReduction_pull_sq
import Theorems.hex_ee.hex_5c.Thm_GlobalTheory_CompanionTheory_EtReduction_lc_red

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EtReduction
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.EtReduction
theorem _root_.solution (hN : LcNat) (H : RIn l) (r : Roots l) (P : PAlg l ⥤ Type) (n j : ℕ)
    (c : CH.H (probe H r (𝟭 (El P) ⋙ CategoryOfElements.π _) (n + 1)).L j) :
    (MSys P j).r n ((lcMor hN H r (𝟭 (El P) ⋙ CategoryOfElements.π _) (n + 1)).pull j c) =
      (lcMor hN H r (𝟭 (El P) ⋙ CategoryOfElements.π _) n).pull j
        ((redMor H r (𝟭 (El P) ⋙ CategoryOfElements.π _) n).pull j c) :=
  pull_sq (F := (probe H r (𝟭 (El P) ⋙ CategoryOfElements.π _) (n + 1)).L)
    (F₁ := CH.modF (AcrEl P (n + 1))) (F₂ := (probe H r (𝟭 (El P) ⋙ CategoryOfElements.π _) n).L)
    (F₃ := CH.modF (AcrEl P n))
    (lcMor hN H r (𝟭 (El P) ⋙ CategoryOfElements.π _) (n + 1)) (Mor.ofNatTrans (redEl P n.le_succ))
    (redMor H r (𝟭 (El P) ⋙ CategoryOfElements.π _) n) (lcMor hN H r (𝟭 (El P) ⋙ CategoryOfElements.π _) n) j
    (fun z => funext fun s => lc_red hN H (s.obj (Fin.last j)).1 n (z s)) c
end GlobalTheory.CompanionTheory.EtReduction
