-- Prove2me | solution 1 for GlobalTheory.OrdDetConj.finite_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:28:58.596031+00:00
-- url     : https://prove2.me/submissions/c3d47eba-07e2-486f-8bc5-cd9f2f0d375a

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_fa.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OrdDetConjFinite
import Theorems.hex_5e.hex_5f.Thm_GlobalTheory_CharValCompare_dt_ne
import Theorems.hex_71.hex_f1.Thm_GlobalTheory_CharValCompare_exists_isFr
import Theorems.hex_ea.hex_8e.Thm_GlobalTheory_CharValCompare_gen_detI
import Theorems.hex_aa.hex_eb.Thm_GlobalTheory_CharValCompare_ordDet_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.ThetaMove GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
noncomputable section
open GlobalTheory GlobalTheory.OrdDetConj
open GlobalTheory.CharValCompare
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace GlobalTheory.OrdDetConj
theorem _root_.solution {N : Submodule (𝓞 E) (Sp E n)} (hN : Submodule.IsLattice E N) :
    {Q : HeightOneSpectrum (𝓞 E) | 0 < ordDet Q N}.Finite := by
  rcases Set.eq_empty_or_nonempty {Q : HeightOneSpectrum (𝓞 E) | 0 < ordDet Q N} with h | ⟨P, -⟩
  · rw [h]; exact Set.finite_empty
  obtain ⟨f, hf⟩ := exists_isFr P hN
  obtain ⟨s, hs, hx⟩ := (mem_locP _ _ _).1 (((gen_detI hf).2 _).2 le_rfl)
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hs (zero_mem _)
  have hx0 : s • dt f ≠ 0 := smul_ne_zero hs0 (dt_ne _)
  refine (HeightOneSpectrum.Support.finite (𝓞 E) (s • dt f)⁻¹).subset fun Q hQ => ?_
  obtain ⟨g, hg⟩ := exists_isFr Q hN
  have h1 := ((gen_detI hg).2 _).1 (le_locP Q _ hx)
  have h2 : Q.valuation E (dt g) < 1 := by
    rw [Set.mem_ofPred_eq, ordDet_eq hg, ordE, neg_pos,
      WithZero.log_lt_iff_lt_exp ((Valuation.ne_zero_iff _).2 (dt_ne _))] at hQ
    exact hQ
  show 1 < Q.valuation E (s • dt f)⁻¹
  rw [map_inv₀, one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0))]
  exact h1.trans_lt h2
end GlobalTheory.OrdDetConj
