-- Prove2me | solution 1 for GlobalTheory.ConjTwist.BaseOf.muC_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:50:07.497432+00:00
-- url     : https://prove2.me/submissions/4955946f-7fbc-4a1b-b617-2c8f86ed1fcc

import Mathlib
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_18.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaWeightArithmeticAtPlaceProof
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
import Definitions.hex_12.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameHeckeCharSplitSupportedEqProdResidue
import Definitions.hex_82.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ToUnitsCompToCircle
import Theorems.hex_d3.hex_fe.Thm_GlobalTheory_ConjTwist_IsLocUnit_eq_one
import Theorems.hex_e8.hex_70.Thm_GlobalTheory_ConjTwist_eq_res_of_chrEq
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_fb.hex_30.Thm_Formalism_L2_Col_Occurs_eq_one
import Theorems.hex_8f.hex_fb.Thm_GlobalTheory_ExportSeries_SplitSet_isIdemAt
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ConjTwist
open GlobalTheory.ExportSeries
open GlobalTheory.IndefiniteRowSideFullHecke.InfinityTypes (pS qS aP aM dShift)
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m)
variable {i}
variable {R}
open GlobalTheory.ConjTwist.BaseOf
variable {B : Base (Vc D i) (Wc D i)} (h : BaseOf R i B)
include h
namespace GlobalTheory.ConjTwist.BaseOf
theorem _root_.solution {t₀ : T0} (hL : R.toLevCh.Is t₀) (hB : B.Good) {PP : Pl D.host.E} (hPP : PP ∈ R.Pg) :
    B.G.muC PP = (R.chi ((i : ℕ) + 1) PP)⁻¹ := by
  obtain ⟨P, h1, h2, hP⟩ := hB.places.split
  have hg : PP ∈ B.G.Pg := h.Pg ▸ hPP
  refine MonoidHom.ext fun u => Units.ext ?_
  obtain ⟨x, hx⟩ := exists_isLocUnit (hP.isIdemAt (h1 hg)) u
  have e1 := hx.eq (hB.tame PP hg)
  have e2 := hx.eq_one hB.de.unram hP h2 (h1 hg) (Finset.disjoint_left.1 hB.places.disj hg)
  obtain ⟨k1, k2⟩ := hx.res
  have e3 := eq_res_of_chrEq (hL.mu0 i) (hP.isIdemAt (h1 hg)) ((R.C.isMu0 i).tame PP) (hL.chi i PP hPP) x hx.off k1 u k2
  rw [Base.mu, MonoidHom.mul_apply, e2, mul_one, h.mu0] at e1
  rw [← e3, e1]
  rfl
end GlobalTheory.ConjTwist.BaseOf
