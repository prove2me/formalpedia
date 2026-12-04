-- Prove2me | Definitions.hex_db.hex_53.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DeRhamPotentiallySemistable_DeRhamPlusCondition_IsDRPlus
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_DeRhamPotentiallySemistable_DeRhamPlusCondition_IsDRPlus
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T14:26:51.798704+00:00
-- url     : https://prove2.me/theorems/db538d82-1c63-511a-96ca-63624b722672
-- title:
--   Is DRPlus
-- statement:
--   Definitions and structural lemmas for Is DRPlus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DeRhamPotentiallySemistable/DeRhamPlusCondition/IsDRPlus.lean

import Definitions.hex_f6.hex_fb.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PotentialSemistability_DeRhamPotSemistableLit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PfDRPst
open Formalism.Per6 GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst
def PotSt {l : ℕ} [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) {d : ℕ}
    (ρ : K.fixingSubgroup →* GL (Fin d) ℚ_[l]) : Prop :=
  ∃ (L : IntermediateField ℚ_[l] (PadicAlgCl l)) (h : K ≤ L), FiniteDimensional ℚ_[l] L ∧
    IsAdm (Bst l : Set (BdR l)) L.fixingSubgroup
      (fun σ => (ρ ⟨σ.1, fix_mono h σ⟩ : Matrix (Fin d) (Fin d) ℚ_[l]))
def IsDRPlus {l : ℕ} [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) {d : ℕ}
    (ρ : K.fixingSubgroup →* GL (Fin d) ℚ_[l]) : Prop :=
  ∃ P Q : Matrix (Fin d) (Fin d) (BdR l),
    (∀ i j, P i j ∈ Set.range (algebraMap (BdRp l) (BdR l))) ∧ P * Q = 1 ∧
    ∀ σ : K.fixingSubgroup, (ρ σ : Matrix (Fin d) (Fin d) ℚ_[l]).map (qQ l) * P.map (σD σ.1) = P
def CorePlus : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K]
    (d : ℕ) (ρ : K.fixingSubgroup →* GL (Fin d) ℚ_[l]),
    Continuous (fun σ => (ρ σ : Matrix (Fin d) (Fin d) ℚ_[l])) → IsDRPlus K ρ → PotSt K ρ
end PfDRPst


