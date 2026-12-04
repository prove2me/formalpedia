-- Prove2me | solution 1 for GlobalTheory.OrdDetConj.ordDet_conjP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:03:22.468583+00:00
-- url     : https://prove2.me/submissions/a7a13a17-7d2c-49dc-88d0-3be2e358383e

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_fa.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OrdDetConjFinite
import Theorems.hex_f7.hex_61.Thm_GlobalTheory_OrdDetConj_ordE_mul
import Theorems.hex_45.hex_a6.Thm_GlobalTheory_OrdDetConj_ordE_star
import Theorems.hex_5e.hex_5f.Thm_GlobalTheory_CharValCompare_dt_ne
import Theorems.hex_71.hex_f1.Thm_GlobalTheory_CharValCompare_exists_isFr
import Theorems.hex_aa.hex_eb.Thm_GlobalTheory_CharValCompare_ordDet_eq
import Theorems.hex_00.hex_c4.Thm_GlobalTheory_CharValCompare_ordE_eq_zero_iff
import Theorems.hex_32.hex_17.Thm_GlobalTheory_CharValCompare_val_dual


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
theorem _root_.solution {N : Submodule (𝓞 E) (Sp E n)} (hN : IsSdLat N) (P : HeightOneSpectrum (𝓞 E)) :
    ordDet (conjPrime₂ P) N = -ordDet P N := by
  obtain ⟨f, hf⟩ := exists_isFr P hN.1
  obtain ⟨f', hf'⟩ := exists_isFr (conjPrime₂ P) hN.1
  have h := val_dual hN hf hf'
  have h0 : star (dt f) ≠ 0 := star_ne_zero.2 (dt_ne _)
  rw [← ordE_eq_zero_iff (mul_ne_zero h0 (dt_ne _)), ordE_mul _ h0 (dt_ne _), ordE_star P (dt_ne _)] at h
  rw [ordDet_eq hf, ordDet_eq hf']
  linear_combination h
end GlobalTheory.OrdDetConj
