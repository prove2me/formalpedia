-- Prove2me | solution 1 for GlobalTheory.SplitUnram.psiUnramAt_of_splitsCompletely
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:39:51.693428+00:00
-- url     : https://prove2.me/submissions/fff5ef01-2d38-4932-8a8a-13248af9f540

import Mathlib
import Definitions.hex_b8.hex_54.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IteratedLiftChains
import Definitions.hex_61.hex_05.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualLatticeDifferentIndex
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTrace
import Definitions.hex_fb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPrimeAdditiveCharacterUnramified
import Theorems.hex_bd.hex_54.Thm_GlobalTheory_SplitUnram_mem_adelicIdeal_codiff_iff
import Theorems.hex_df.hex_b7.Thm_GlobalTheory_SplitUnram_not_dvd_different
import Theorems.hex_f6.hex_8a.Thm_GlobalTheory_SplitUnram_count_codiff_eq_zero
import Theorems.hex_3d.hex_8c.Thm_GlobalTheory_SplitUnram_not_mem_sq_of_ext
import Theorems.hex_c6.hex_9c.Thm_GlobalTheory_StdDual_char_fin_add
import Theorems.hex_cf.hex_82.Thm_GlobalTheory_StdDual_codiff_ne_zero
import Theorems.hex_a3.hex_e1.Thm_GlobalTheory_StdDual_mem_adelicIdeal_codiff_iff
import Theorems.hex_a7.hex_05.Thm_GlobalTheory_StdDual_one_le_codiff
import Theorems.hex_0b.hex_45.Thm_GlobalTheory_StdRat_stdChar_fin_rat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta GlobalTheory.Idele WithZero
open GlobalTheory.StdDual (codiff codiff_ne_zero one_le_codiff char_fin_add)
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SplitUnram
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.SplitUnram
theorem _root_.solution : ∀ (D : D7) (p : ℕ) (ψ : AddChar (AF D.host.F) ℂ),
    GlobalTheory.IndefiniteRowSideFullHecke.IteratedLiftChains.SplitsCompletely D p → IsStdChar D ψ (-1) →
    ∀ v : HeightOneSpectrum (𝓞 D.host.F), (p : 𝓞 D.host.F) ∈ v.asIdeal → GlobalTheory.IndefiniteRowSideFullHecke.IteratedLiftChains.PsiUnramAt ψ v := by
  intro D p ψ hp hψ v hv α hα
  have hc := count_codiff_eq_zero v
    (not_dvd_different hp.1 v hv (not_mem_sq_of_ext (fun w hw => (hp.2 w hw).2) v))
  have h := mem_adelicIdeal_codiff_iff hψ.1.1 (GlobalTheory.StdRat.stdChar_fin_rat D ψ hψ) α
  have h' : (∀ β ∈ Formalism.MainNotions.StandardLattice.intAf D.host.F, ψ (pairA D.host.F 0 (α * β)) = 1) ↔
      α ∈ adelicIdeal (codiff D.host.F) := by
    rw [h]
    exact forall_congr' fun β => by rw [mul_comm]; rfl
  rw [h', mem_adelicIdeal_iff codiff_ne_zero, HeightOneSpectrum.mem_adicCompletionIntegers]
  constructor
  · intro H
    have := H v
    rwa [hc, neg_zero, exp_zero] at this
  · intro H w
    by_cases hw : w = v
    · subst hw
      rw [hc, neg_zero, exp_zero]
      exact H
    · have h0 : α w = 0 := hα w hw
      rw [h0, map_zero]
      exact zero_le
end GlobalTheory.SplitUnram
