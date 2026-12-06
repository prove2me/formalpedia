-- Prove2me | Definitions.hex_be.hex_b7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_RHofLev
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_RHofLev
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T06:46:41.01654+00:00
-- url     : https://prove2.me/theorems/beb7e4e9-8d23-5890-ac5a-8307ecb1d7bf
-- title:
--   RHof Lev
-- statement:
--   Definitions and structural lemmas for RHof Lev, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/ValuationChainProofs/RHofLev.lean

import Mathlib
import Definitions.hex_58.hex_af.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RestrictionInclusions_PullHcId
import Definitions.hex_2e.hex_5c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_GaloisCupProducts_NmHONmPullBBMap
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Theorems.hex_9b.hex_35.Thm_GlobalTheory_CompanionTheory_AlmostFinite_BS_ext
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext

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
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
namespace CrystallineSemistableComparison.Pb.Kap
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (S : LevSys (per l K)) (hS : S.Good) (hC : ∀ m, (S.L m).CrisOK)
namespace LevelIdentityMorphisms
def idMor (M : Model l K) (n : ℕ) :
    GlobalTheory.LogCris.Mor (B.Lc (B.schFn M.p) (okToOC l K) false n) (B.Lc (B.schFn M.p) (okToOC l K) false n) (RingHom.id _) :=
  B.crMor (F := B.schFn M.p) (F' := B.schFn M.p) (b := B.bs l false n) (b' := B.bs l false n) (ht := rfl) (ht' := rfl)
    (RingHom.id _) rfl (DPMorphism.id _).isDPMorphism (𝟙 _) (fun _ _ _ => rfl)
abbrev idOm (M : Model l K) (n : ℕ) :
    CH.Mor (B.Oc (B.schFn M.p) (okToOC l K) false n) (B.Oc (B.schFn M.p) (okToOC l K) false n) (RingHom.id (Acris l)) :=
  B.omMor (idMor M n) (RingHom.id (Acris l)) (fun _ => rfl)
def idEta (M : Model l K) (n : ℕ) : (CH.Mor.id (B.Oc (B.schFn M.p) (okToOC l K) false n)).G ⟶ (idOm M n).G where
  app T := LevelPullbackIdentities.thHom ⟨fun j => Empty.elim j⟩ rfl (RingHom.id T.B) (fun r => rfl) (DPMorphism.id T.δ).isDPMorphism
    (fun _ h => h)
    (Subtype.ext (Prod.ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun a => LevelPullbackIdentities.qid _ (fun _ h => h) _))
      (LevelPullbackIdentities.spec_qid _ (fun _ h => h) _)))
  naturality _ _ f := Thick.Hom.ext (RingHom.ext fun _ => rfl) (funext fun j => Empty.elim j)
end LevelIdentityMorphisms
end CrystallineSemistableComparison.Pb.Kap


