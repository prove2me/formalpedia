-- Prove2me | Definitions.hex_36.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalProductsTendstoFrameStabiliser
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalProductsTendstoFrameStabiliser
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T11:55:55.364449+00:00
-- url     : https://prove2.me/theorems/3664beba-7a57-50e7-86d6-898ac964ad9b
-- title:
--   Exists Local Products Tendsto Frame Stabiliser
-- statement:
--   Definitions and structural lemmas for Exists Local Products Tendsto Frame Stabiliser, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLocalProductsTendstoFrameStabiliser.lean

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_da.hex_db.Thm_GlobalTheory_IdemSupport_cA_algebraMap
import Theorems.hex_a0.hex_22.Thm_GlobalTheory_IdemSupport_piece_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
section Indicator
variable (F : Type) [Field F] [NumberField F]
def intFam (x : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletionIntegers F) : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F :=
  RestrictedProduct.structureMap (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
    (fun v => (v.adicCompletionIntegers F : Set (v.adicCompletion F))) cofinite x
open Classical in

def indA (s : Finset (HeightOneSpectrum (𝓞 F))) : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F :=
  intFam F fun v => if v ∈ s then 1 else 0
theorem evalV_indA_of_mem {s : Finset (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)} (h : v ∈ s) :
    evalV F v (indA F s) = 1 := by
  classical
  show ((if v ∈ s then (1 : v.adicCompletionIntegers F) else 0 : v.adicCompletionIntegers F) : v.adicCompletion F) = 1
  rw [if_pos h]
  rfl
theorem evalV_indA_of_notMem {s : Finset (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)} (h : v ∉ s) :
    evalV F v (indA F s) = 0 := by
  classical
  show ((if v ∈ s then (1 : v.adicCompletionIntegers F) else 0 : v.adicCompletionIntegers F) : v.adicCompletion F) = 0
  rw [if_neg h]
  rfl
theorem af_ext {a b : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F} (h : ∀ v, evalV F v a = evalV F v b) : a = b := Subtype.ext (funext fun v => h v)
theorem indA_mul_self (s : Finset (HeightOneSpectrum (𝓞 F))) : indA F s * indA F s = indA F s := by
  apply af_ext F
  intro v
  rw [map_mul]
  by_cases h : v ∈ s
  · rw [evalV_indA_of_mem F h, mul_one]
  · rw [evalV_indA_of_notMem F h, mul_zero]
end Indicator
section Generic
variable {A B : Type} [CommRing A] [CommRing B] {n : Type} [Fintype n] [DecidableEq n]
end Generic
variable {D : D7}
def idemE (D : D7) (s : Finset (HeightOneSpectrum (𝓞 D.host.F))) : AE D :=
  algebraMap (AF D.host.F) (AE D) (pairA D.host.F 0 (indA D.host.F s))
theorem pairA_mul (F : Type) [Field F] [NumberField F] (a b : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F) :
    pairA F 0 a * pairA F 0 b = pairA F 0 (a * b) := by
  show ((0 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Ainf F) * 0, a * b) = ((0 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Ainf F), a * b)
  rw [mul_zero]
theorem idemE_mul_self (s : Finset (HeightOneSpectrum (𝓞 D.host.F))) : idemE D s * idemE D s = idemE D s := by
  unfold idemE
  rw [← map_mul, pairA_mul, indA_mul_self]
def cutAt (V : HSp D) (g : GA D V) (s : Finset (HeightOneSpectrum (𝓞 D.host.F))) : GA D V :=
  ⟨piece (idemE_mul_self s) g.1, piece_mem _ _ (idemE_mul_self s) (cA_algebraMap _) g.2⟩
end GlobalTheory.LocalApprox
end


