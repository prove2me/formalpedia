-- Prove2me | Definitions.hex_95.hex_e9.Def_Development_WeilBound_CoreStatements_HeckeCharacterDeRham_DeRhamHeckeResults_PotentiallySemistableDeRham_SemistableDeRhamStatement_Second
-- name    : Development_WeilBound_CoreStatements_HeckeCharacterDeRham_DeRhamHeckeResults_PotentiallySemistableDeRham_SemistableDeRhamStatement_Second
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T13:46:34.763141+00:00
-- url     : https://prove2.me/theorems/95e94ce2-870d-560d-b872-9606a90d0edd
-- title:
--   Second
-- statement:
--   Definitions and structural lemmas for Second, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HeckeCharacterDeRham/DeRhamHeckeResults/PotentiallySemistableDeRham/SemistableDeRhamStatement/Second.lean

import Mathlib
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace DeRhamPotentiallySemistable.DRPst
open Formalism.Per6 GroundTheory.PAdicHodge
variable (l : ℕ) [Fact l.Prime]
def qQ : ℚ_[l] →+* BdR l := (algebraMap (BdRp l) (BdR l)).comp (algebraMap ℚ_[l] (BdRp l))
def iC : ACris.ACris ℂ_[l] l →+* BdR l :=
  (algebraMap (BdRp l) (BdR l)).comp (ACris.iota ℂ_[l] l)
def tQ : BdR l := iC l (tA l)
def uQ : BdR l := algebraMap (BdRp l) (BdR l) (uBdR l)
def Bst : Subring (BdR l) :=
  Subring.closure (Set.range (iC l) ∪ {((l : BdR l))⁻¹, (tQ l)⁻¹, uQ l})
variable {l}
def IsAdm (S : Set (BdR l)) {d : ℕ} (G : Subgroup (PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l))
    (r : G → Matrix (Fin d) (Fin d) ℚ_[l]) : Prop :=
  ∃ P Q : Matrix (Fin d) (Fin d) (BdR l), (∀ i j, P i j ∈ S ∧ Q i j ∈ S) ∧ P * Q = 1 ∧
    ∀ σ : G, (r σ).map (qQ l) * P.map (σD σ.1) = P
theorem fix_mono {K L : IntermediateField ℚ_[l] (PadicAlgCl l)} (h : K ≤ L)
    (σ : L.fixingSubgroup) : σ.1 ∈ K.fixingSubgroup :=
  IntermediateField.fixingSubgroup_antitone h σ.2
end DeRhamPotentiallySemistable.DRPst
open Formalism.Per6 GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst in

def DeRhamPotentiallySemistable.DeRhamPotSemistable2 : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K]
    (d : ℕ) (ρ : K.fixingSubgroup →* GL (Fin d) ℚ_[l]),
    Continuous (fun σ => (ρ σ : Matrix (Fin d) (Fin d) ℚ_[l])) →
    IsAdm Set.univ K.fixingSubgroup (fun σ => (ρ σ : Matrix (Fin d) (Fin d) ℚ_[l])) →
    ∃ (L : IntermediateField ℚ_[l] (PadicAlgCl l)) (h : K ≤ L), FiniteDimensional ℚ_[l] L ∧
      IsAdm (Bst l : Set (BdR l)) L.fixingSubgroup
        (fun σ => (ρ ⟨σ.1, fix_mono h σ⟩ : Matrix (Fin d) (Fin d) ℚ_[l]))


