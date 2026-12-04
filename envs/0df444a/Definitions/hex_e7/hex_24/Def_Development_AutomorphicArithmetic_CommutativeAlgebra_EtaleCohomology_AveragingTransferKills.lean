-- Prove2me | Definitions.hex_e7.hex_24.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_AveragingTransferKills
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_AveragingTransferKills
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:58:51.227113+00:00
-- url     : https://prove2.me/theorems/e7244692-3a50-55de-bf80-57c684f98f96
-- title:
--   Averaging Transfer Kills
-- statement:
--   Definitions and structural lemmas for Averaging Transfer Kills, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/AveragingTransferKills.lean

import Definitions.hex_8a.hex_bb.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_PullbackDecomposition
import Definitions.hex_4e.hex_77.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CrystallineAlgebraAlgebraMap
import Definitions.hex_4c.hex_fb.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TheoryEx
import Definitions.hex_d7.hex_73.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SumTransport
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits GroundTheory.PAdicHodge CrystallineSemistableComparison
namespace UpperTheory.Ru.crystallineComparison
open UpperTheory.Gal.crystallineComparison
variable {l : ℕ} [Fact l.Prime]
abbrev coefT (l : ℕ) [Fact l.Prime] (n : ℕ) : Test l ⥤ ModuleCat.{0} (Acris l) :=
  CH.modF (testι l ⋙ AcrA l n)
def pullT {Q P : PAlg l ⥤ Type} (p : Q ⟶ P) (n : ℕ) :
    CH.Mor (CategoryOfElements.π (testι l ⋙ P) ⋙ coefT l n)
      (CategoryOfElements.π (testι l ⋙ Q) ⋙ coefT l n) (RingHom.id _) := pullMor p n
end UpperTheory.Ru.crystallineComparison


