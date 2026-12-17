-- Prove2me | solution 1 for UpperTheory.Lit.Car.csdMonoOdd_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:14:10.681176+00:00
-- url     : https://prove2.me/submissions/087924c5-701a-4cd8-891a-416d97108c65

import Definitions.hex_30.hex_3d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_MemOfInduces
import Definitions.hex_18.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SemisimpleLevels_SsMonoOdd
import Definitions.hex_42.hex_ff.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_FillOdd
import Theorems.hex_3f.hex_bb.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_away
import Theorems.hex_18.hex_32.Thm_GlobalTheory_CsdBack_isCsd_of_paired
import Theorems.hex_b0.hex_c5.Thm_GlobalTheory_FinWeilO_IsLatRep_cont
import Theorems.hex_48.hex_4b.Thm_GlobalTheory_GalOfCusp_IsGalRepOf_isPstAt
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_44.hex_8a.Thm_GlobalTheory_Published_DeRhamPotSemistable_isPstAt
import Theorems.hex_e8.hex_70.Thm_GlobalTheory_Published_GaloisRepOfPolarizedCuspidal_of_isCsd
import Theorems.hex_6b.hex_5e.Thm_GlobalTheory_SqZero_IsLieBasisOver_away
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_e5.hex_ec.Thm_GlobalTheory_AlgInfChar_exists_dualInfChar
import Theorems.hex_1c.hex_c0.Thm_GlobalTheory_CuspRep_ParLaws_hasInfChar_infChar
import Theorems.hex_d0.hex_2b.Thm_GlobalTheory_Pst_Induces_valuation_lt_one_iff
import Theorems.hex_09.hex_f4.Thm_UpperTheory_V_AlgRepEndIrreducible_wigner


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section

open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.ContraPair
open scoped commutatorElement
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

namespace UpperTheory.Lit.Car

private theorem regAlg_of_coh (E : Type) [Field E] [NumberField E] [IsTotallyComplex E]
    (a : ℕ) (π : CuspSub E a) (hπ : GlobalTheory.GKCoh.IsCohomological π) : (CG.mk π).IsRegAlg := by
  refine (GlobalTheory.CuspRep.CG.isRegAlg_iff _).2 fun τ => ?_
  obtain ⟨Ξ, hΞ⟩ := hπ
  choose m' h1 h2 h3 using fun σ => GlobalTheory.AlgInfChar.exists_dualInfChar E a Ξ σ
  have e : (fun σ => (CG.mk π).infChar σ) = m' := by
    by_contra hne
    exact UpperTheory.V.AlgRepEndIrreducible.wigner E a π Ξ _ m' (fun σ => GlobalTheory.CuspRep.ParLaws.hasInfChar_infChar (CG.mk π) σ) h1 hne hΞ
  rw [show (CG.mk π).infChar τ = m' τ from congrFun e τ]
  exact ⟨h2 τ, h3 τ⟩

private theorem mem_of_induces {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {l : ℕ}
    [Fact l.Prime] {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 F)} (h : IsPlaceOver A w) {O : Type} [CommRing O]
    [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l F Ω (Dec (F := F) A) O) (hj : GlobalTheory.Pst.Induces Bw) :
    ((l : ℕ) : 𝓞 F) ∈ w.asIdeal := by
  rw [← h, hj.valuation_lt_one_iff]
  have : Bw.j (algebraMap F Ω (((l : ℕ) : 𝓞 F) : F)) = algebraMap ℚ_[l] (Om l) (l : ℚ_[l]) := by simp
  rw [this, PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

section
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

end

end UpperTheory.Lit.Car

end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.ContraPair
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Car
namespace UpperTheory.Lit.Car
theorem _root_.solution (hF : GlobalTheory.Published.AutomorphicFormsFiniteGL) (hGK : GlobalTheory.Published.GelfandKazhdanDual)
    (hG : GlobalTheory.Published.GaloisRepOfPolarizedCuspidal) (hB : GlobalTheory.Published.DeRhamPotSemistable) (h1 : LocalGlobalAboveLAlt.LocalGlobalSubnormal) :
    UpperTheory.V.Lev.CsdMonoOdd := by
  intro E Ω _ _ _ _ _ _ l _ ι a ha _ π hd hcoh
  have hreg := UpperTheory.Lit.Car.regAlg_of_coh E a π hcoh
  have hc : π.IsCsd := GlobalTheory.CsdBack.isCsd_of_paired hF E a π (hGK E a π) hd
  obtain ⟨r, wt, HT, hr⟩ := hG.of_isCsd Ω ι (by omega) hreg hc
  refine ⟨r, hr.cont, hr.ss, hr.away, fun P AI hT w A h O _ _ _ Bw hj =>
    ⟨hT.elim fun T => hr.isPstAt hB T h Bw hj, fun σ hσ rc hrc => ?_⟩⟩
  exact (h1 E Ω l ι a ha π hc hreg r wt HT hr P AI hT w (UpperTheory.Lit.Car.mem_of_induces h Bw hj) A h O Bw hj σ hσ rc hrc).2.1.1
end UpperTheory.Lit.Car
