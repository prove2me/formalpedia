-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.DetSpec.val_compAt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:46:37.355465+00:00
-- url     : https://prove2.me/submissions/7ccbb158-7863-4c16-a921-de7403b1c77f

import Mathlib
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValDetSubOneLt
import Theorems.hex_fe.hex_93.Thm_GlobalTheory_Mem_Col2_DetSpec_val_det_le
import Theorems.hex_97.hex_a6.Thm_GlobalTheory_Mem_Col2_DetSpec_det_kMat
import Theorems.hex_56.hex_68.Thm_GlobalTheory_Mem_Col2_DetSpec_val_kMat_le
import Theorems.hex_d1.hex_30.Thm_GlobalTheory_Mem_Col2_DetSpec_compAt_eq
import Theorems.hex_05.hex_41.Thm_GlobalTheory_CharValCompare_conjP_conjP
import Theorems.hex_32.hex_17.Thm_GlobalTheory_CharValCompare_val_dual
import Theorems.hex_d7.hex_f9.Thm_GlobalTheory_Mem_Col2_adAt_finAf
import Theorems.hex_a1.hex_de.Thm_GlobalTheory_Mem_Col2_valuation_star
import Theorems.hex_7d.hex_35.Thm_GlobalTheory_Mem_Col2_valued_algebraMap
import Theorems.hex_e2.hex_16.Thm_GlobalTheory_Mem_Col2_valued_sigR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF)
open GlobalTheory.CharValCompare (IsFr dt)
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.DetSpec
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E] {n : ℕ}
  {hc : Formalism.BasicNotions.CMData F E}
namespace GlobalTheory.Mem.Col2.DetSpec
theorem _root_.solution {g : GL (Fin n) (AfE F E)} {a : Ideles E} (h : IsDetLift hc g a) {N : Submodule (𝓞 E) (Sp E n)}
    (hN : IsSdLat N) (hg : Formalism.L2.Herm.Carries g (stdLat E n) N) {fr : HeightOneSpectrum (𝓞 E) → Sp E n ≃ₗ[E] Sp E n}
    (hf : ∀ P, IsFr P N (fr P)) (P : HeightOneSpectrum (𝓞 E)) :
    Valued.v (compAt P a) = P.valuation E (dt (fr P)) * Valued.v (compAt (conjPrime₂ P) a) := by
  have k : ∀ P : HeightOneSpectrum (𝓞 E), P.valuation E (dt (fr P)) * Valued.v (compAt (conjPrime₂ P) a) ≤ Valued.v (compAt P a) := by
    intro P
    rw [compAt_eq h P, map_mul, valued_sigR, adAt_finAf, ← valued_algebraMap, ← det_kMat P g, map_mul]
    exact mul_le_mul_left (mul_le_of_le_one_right' (val_det_le _ (val_kMat_le hg (hf P)))) _
  refine le_antisymm ?_ (k P)
  have k2 := k (conjPrime₂ P)
  have k3 := CharValCompare.val_dual hN (hf P) (hf (conjPrime₂ P))
  rw [map_mul, valuation_star] at k3
  rw [CharValCompare.conjP_conjP] at k2 k3
  calc Valued.v (compAt P a) = P.valuation E (dt (fr P)) * ((conjPrime₂ P).valuation E (dt (fr (conjPrime₂ P))) * Valued.v (compAt P a)) := by
        rw [← mul_assoc, k3, one_mul]
    _ ≤ _ := mul_le_mul_right k2 _
end GlobalTheory.Mem.Col2.DetSpec
