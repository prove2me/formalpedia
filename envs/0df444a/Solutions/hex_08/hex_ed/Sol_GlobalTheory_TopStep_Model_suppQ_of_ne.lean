-- Prove2me | solution 1 for GlobalTheory.TopStep.Model.suppQ_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:51:20.289625+00:00
-- url     : https://prove2.me/submissions/70173eed-0e5e-4e9f-acc6-bbdacc1cac46

import Mathlib
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_b8.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelGroupNeTopNeBot
import Theorems.hex_02.hex_e9.Thm_GlobalTheory_TopStep_Model_entB_topQ
import Theorems.hex_dd.hex_c4.Thm_GlobalTheory_TopStep_atNL_last
import Theorems.hex_35.hex_2d.Thm_GlobalTheory_TopStep_cond_of_ite_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.TopStep GlobalTheory.TopStep.Model
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {m2 : ℕ}
namespace GlobalTheory.TopStep.Model
theorem _root_.solution (hm : R.m = m2 + 2) {P : rowSG Pr sel mu} (hP : P.1 ∉ Pr.vGs) {y : HomE X.E (R.N (m2 + 1)) (R.N R.m)}
    {y' : Sp X.E (R.N (m2 + 1))} (h : locTop Ch sel mu cst m2 P y y' ≠ 0) : SuppQ P.1 cst.M y := by
  unfold locTop at h
  have hA := left_ne_zero_of_mul h
  have hB := right_ne_zero_of_mul h
  unfold ftY at hB
  rw [if_neg hP] at hB
  have hB' := cond_of_ite_ne_zero hB
  unfold PhiTop at hA
  rw [if_neg hP] at hA
  unfold LocE.PhiQ at hA
  have hA' := cond_of_ite_ne_zero hA
  intro s
  refine ⟨fun i => ?_, ?_⟩
  · have hi : i.1 < R.N R.m - 1 + 0 := i.2
    have hs : s.1 < R.N (m2 + 1) + cOf R (m2 + 1) := by have := s.2; omega
    have e := hA'.1 i.1 s.1 hi hs
    rw [entB_topQ hm, dif_pos ⟨i.2, s.2⟩] at e
    exact e
  · have e := hB' s
    rwa [LinearMap.comp_apply, atNL_last] at e
end GlobalTheory.TopStep.Model
