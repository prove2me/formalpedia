-- Prove2me | solution 1 for GlobalTheory.RegSupp.mem_iwahori_valued
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:20:23.028124+00:00
-- url     : https://prove2.me/submissions/16e2ec60-4816-4f88-a5fe-71092cc670d7

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_06.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCyclicOfFiniteQuotient
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_67.hex_6d.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IwahoriSubgroup
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_bb.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRegularSemisimpleOfTestFunctionNeZero
import Theorems.hex_33.hex_68.Thm_Formalism_L2_Pj_DatLin_blk_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_8a.hex_ec.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IwahoriSubgroup_mem_iwahoriInt_iff
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.TruncKer
open GlobalTheory.Orb
open GlobalTheory GlobalTheory.RegSupp
namespace GlobalTheory.RegSupp
theorem _root_.solution {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
    {g : GL (Fin n) (Fv F v)} :
    letI := GlobalTheory.LocalData.complRel v
    haveI := GlobalTheory.LocalData.isLocalField v
    g ∈ GlobalTheory.SmGL.iwahori (Fv F v) (Fin n) → g ∈ GlobalTheory.IndefiniteRowSideFullHecke.IwahoriSubgroup.iwahori (Fv F v) n := by
  letI := GlobalTheory.LocalData.complRel v
  haveI := GlobalTheory.LocalData.isLocalField v
  intro hg
  haveI hc : (Valued.v : Valuation (Fv F v) (WithZero (Multiplicative ℤ))).Compatible :=
    Valuation.Compatible.ofValuation _
  have he : (ValuativeRel.valuation (Fv F v)).IsEquiv Valued.v := ValuativeRel.isEquiv _ _
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.1 hg
  have hle : (ValuativeRel.valuation (Fv F v)).integer ≤ GlobalTheory.IndefiniteRowSideFullHecke.IwahoriSubgroup.Int (Fv F v) :=
    fun x hx => he.le_one_iff_le_one.1 hx
  refine Subgroup.mem_map.2 ⟨Matrix.GeneralLinearGroup.map (Subring.inclusion hle) h, ?_, ?_⟩
  · rw [GlobalTheory.IndefiniteRowSideFullHecke.IwahoriSubgroup.mem_iwahoriInt_iff]
    intro i j hij
    have hb := (Subgroup.mem_comap.1 hh) (i := i) (j := j) (by
      rw [show i = (GlobalTheory.SmGL.points (Fin n)) ⟨i, ()⟩ from rfl, show j = (GlobalTheory.SmGL.points (Fin n)) ⟨j, ()⟩ from rfl,
        GlobalTheory.SmGL.blk_apply, GlobalTheory.SmGL.blk_apply]
      exact hij)
    change IsLocalRing.residue _ (h.1 i j) = 0 at hb
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      (Valuation.integer.integers _).isUnit_iff_valuation_eq_one] at hb
    have h1 : ValuativeRel.valuation (Fv F v) ((h.1 i j : _) : Fv F v) < 1 :=
      lt_of_le_of_ne (h.1 i j).2 hb
    exact he.lt_one_iff_lt_one.1 h1
  · ext i j
    rfl
end GlobalTheory.RegSupp
