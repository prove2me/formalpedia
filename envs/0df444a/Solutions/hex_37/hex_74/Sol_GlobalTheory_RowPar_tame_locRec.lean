-- Prove2me | solution 1 for GlobalTheory.RowPar.tame_locRec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T19:44:45.769687+00:00
-- url     : https://prove2.me/submissions/1c6ea966-35ed-4c1f-878a-a08586311bc1

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_72.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SetAutSelfNaut
import Definitions.hex_5f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GEquivIntL
import Definitions.hex_2f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeAlgebraCompUnitaryGroupAntidiagTransportMemStatement
import Definitions.hex_c4.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryTorusUnipotentCosetTransportIffStatement
import Definitions.hex_ae.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitarySatakeInvariantAntidiagTransportStatement
import Definitions.hex_d3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertHeckeOperatorIndepOfInertDatumStatement
import Definitions.hex_b5.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleRepIsotypicOfCentraliserFactorStatement
import Definitions.hex_81.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryFiniteAdelesSplitPlaceDecompositionStatement
import Definitions.hex_35.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingHomExtAdicCompletion
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_74.hex_bf.Thm_GlobalTheory_CuspRep_ParLaws_isRec_locRec
import Theorems.hex_0f.hex_ae.Thm_GlobalTheory_LocLanglands_fixed_ne_bot_of_equiv
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_0b.hex_e3.Thm_GlobalTheory_SmGL_IrrRep_nonempty_equiv_rep
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting
  NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.RowPar
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.SmGL GlobalTheory.LocLanglands
namespace GlobalTheory.RowPar
theorem _root_.solution {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} (hL : GlobalTheory.Published.LocalLanglandsGL) (h : IsPlaceOver A w) {n : ℕ}
    (τ : IrrRep (GL (Fin n) (w.adicCompletion E)))
    (hf : GlobalTheory.PRep.fixed τ.ρ (GlobalTheory.SplitWeil.KOne (w.adicCompletion E) (Fin n)) ≠ ⊥) :
    (GlobalTheory.CuspRep.ParLaws.locRec hL h (cls τ)).tame := by
  obtain ⟨_, _, _, -, H⟩ := GlobalTheory.CuspRep.ParLaws.isRec_locRec hL h
  have hx : GlobalTheory.PRep.fixed (cls τ).rep (GlobalTheory.SplitWeil.KOne (w.adicCompletion E) (Fin (cls τ).1)) ≠ ⊥ :=
    GlobalTheory.LocLanglands.fixed_ne_bot_of_equiv (IrrRep.nonempty_equiv_rep τ).some.symm hf
  obtain ⟨m, b, hb, hw⟩ := (H.depth _).1 hx
  rw [← hb, GlobalTheory.WeilDeligne.WD.tame_mk]
  intro g hg
  refine hw g ⟨GlobalTheory.WeilDeligne.Wild_le_Ine hg, fun x hx0 => ?_⟩
  have h1 := hg x hx0
  have e : ((g : G E Ω) x - x) = ((g : G E Ω) x / x - 1) * x := by field_simp
  rw [e, map_mul]
  have h2 : (0 : _) < A.valuation x := by
    rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff _).2 hx0
  calc A.valuation ((g : G E Ω) x / x - 1) * A.valuation x < 1 * A.valuation x := by
        exact mul_lt_mul_of_pos_right h1 h2
    _ = A.valuation x := one_mul _
end GlobalTheory.RowPar
