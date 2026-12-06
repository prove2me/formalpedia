-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.Rd_eq_abs
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:40:21.401474+00:00
-- url     : https://prove2.me/submissions/cd4d42f3-2aeb-4321-b772-55c3ac6ed309

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_d8.hex_d3.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_Rd_famOf
import Theorems.hex_86.hex_cf.Thm_Formalism_MainNotions_J_logWeight_nonneg
import Theorems.hex_6d.hex_52.Thm_Formalism_MainNotions_J_mu_diff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)
theorem solution (hm : D.R.m = m) (hdef : DV.NprimeDef D L) (u : D.what₂.Word) (hfg : (D.div.Nu u).L.FG)
    (hne : (D.div.Nu u).L ≠ ⊥) :
    (famOf L m A).Rd u = |(D.div.Nu u).mu - (L.NuH u).mu - ∑ w ∈ L.supp, SizeData₂.sz w (L.sg u w)| := by
  rw [J.mu_diff D L hdef u (D.div_good.2 u) hfg hne, ← Finset.sum_sub_distrib, Rd_famOf L m A hm]
  have h : ∀ w ∈ L.supp, 2 * SizeData₂.lwP w * (⌊DV.ur D w (L.sg u w)⌋ : ℝ) - SizeData₂.sz w (L.sg u w) =
      -(2 * SizeData₂.lwP w * Int.fract (DV.ur D w (L.sg u w))) := by
    intro w _
    unfold SizeData₂.sz Int.fract DV.ur
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_neg_distrib, abs_neg, abs_of_nonneg]
  exact Finset.sum_nonneg (fun w _ => mul_nonneg (mul_nonneg (by norm_num) (J.logWeight_nonneg w)) (Int.fract_nonneg _))
