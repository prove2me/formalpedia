-- Prove2me | Definitions.hex_77.hex_46.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_SchemeRes
-- name    : ReciprocityTheory_AnalyticForms_RegularLocalRings_SchemeRes
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T15:53:38.707144+00:00
-- url     : https://prove2.me/theorems/7746a69b-cda4-5673-a774-5293bf6d48c3
-- title:
--   Scheme Res
-- statement:
--   Definitions and structural lemmas for Scheme Res, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/SchemeRes.lean

import Definitions.hex_b6.hex_69.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsSncDataW
import Definitions.hex_20.hex_53.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WeightedSieveThreeParameter
import Definitions.hex_f2.hex_44.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_NormEvalLeOfVarsSubset
import Definitions.hex_c9.hex_a1.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WCharts
import Definitions.hex_07.hex_ae.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_NeZeroOfSpanEqMaximalIdeal
import Theorems.hex_6b.hex_52.Thm_ReciprocityTheory_AnForm_R_WData_comp_eq
import Theorems.hex_7d.hex_6e.Thm_ReciprocityTheory_AnForm_R_WData_compactSpace
import Theorems.hex_1b.hex_40.Thm_ReciprocityTheory_AnForm_R_WData_compat
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_2a.hex_73.Thm_ReciprocityTheory_AnForm_R_WData_dim_coord
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_6b.hex_fb.Thm_ReciprocityTheory_AnForm_R_WData_inj
import Theorems.hex_3c.hex_7f.Thm_ReciprocityTheory_AnForm_R_WData_inv
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding
import Theorems.hex_b4.hex_96.Thm_ReciprocityTheory_AnForm_R_WData_isOpen_alt_bis
import Theorems.hex_f0.hex_fc.Thm_ReciprocityTheory_AnForm_R_WData_le_bd
import Theorems.hex_69.hex_5a.Thm_ReciprocityTheory_AnForm_R_WData_lift_mem
import Theorems.hex_eb.hex_55.Thm_ReciprocityTheory_AnForm_R_WData_lift_one
import Theorems.hex_15.hex_e6.Thm_ReciprocityTheory_AnForm_R_WData_mult
import Theorems.hex_6c.hex_9d.Thm_ReciprocityTheory_AnForm_R_WData_regular_coord
import Theorems.hex_6c.hex_78.Thm_ReciprocityTheory_AnForm_R_WData_surj
import Theorems.hex_b1.hex_13.Thm_ReciprocityTheory_AnForm_R_WData_t2Space
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_11.hex_ee.Thm_ReciprocityTheory_AnForm_R_WData_zero_bd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.AnForm.R
open MvPolynomial
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
open Classical in

def WData.idxEquiv (w : WData P D hP) : w.Idx ≃ Fin (Fintype.card w.Idx) :=
  Fintype.equivFin w.Idx
open Classical in

def WData.toAlgRes (w : WData P D hP) {e : ℕ} (he : ∀ x : w.M, ringKrullDim (w.W.presheaf.stalk x.1) = e)
    (hD : IsMultiHomogIdeal D) (hcomp : ∀ Q ∈ P.minimalPrimes, IsRelevant Q → ¬ D ≤ Q) :
    AlgRes ι P D e where
  M := w.M
  top := w.topology
  compact := w.compactSpace
  t2 := w.t2Space
  n := Fintype.card w.Idx
  amb i := (w.pres (w.idxEquiv.symm i).1 (w.idxEquiv.symm i).2).n
  ideal i := (w.pres (w.idxEquiv.symm i).1 (w.idxEquiv.symm i).2).K
  src i := w.src (w.idxEquiv.symm i)
  isOpen_alt_bis i := w.isOpen_alt_bis _
  cover x := by
    obtain ⟨c, hc⟩ := w.cover x
    exact ⟨w.idxEquiv c, by simpa using hc⟩
  coord i := w.coord (w.idxEquiv.symm i)
  isEmbedding i := w.isEmbedding _
  image i := w.image _
  trans i j := w.trans _ _
  regular i := w.regular_coord _
  dim i x hx := w.dim_coord he _ x hx
  lift i := w.lift (w.idxEquiv.symm i)
  lift_one i := w.lift_one _
  lift_mem i := w.lift_mem _
  compat i j := w.compat _ _
  surj z hz hzD := by
    obtain ⟨c, x, hx, h⟩ := w.surj hD z hz hzD
    obtain ⟨i, rfl⟩ := w.idxEquiv.symm.surjective c
    exact ⟨i, x, hx, h⟩
  inj i j := w.inj hD _ _
  inv i := w.inv hD _
  bd i := w.bd (w.idxEquiv.symm i)
  le_bd i := w.le_bd _
  zero_bd i := w.zero_bd hD _
  rc := w.rc
  comp := w.comp
  sncAt i := w.sncAt he _
  comp_eq i := w.comp_eq he _
  mult f a hf hfP hzero := by
    obtain ⟨m, hm⟩ := w.mult he hD hcomp f a hf hfP hzero
    exact ⟨m, fun i x hx => hm _ x hx⟩
end
end ReciprocityTheory.AnForm.R


