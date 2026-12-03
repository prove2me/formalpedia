-- Prove2me | solution 1 for Formalism.MainNotions.N.KTate.finrank_Ff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:55:47.093529+00:00
-- url     : https://prove2.me/submissions/0e30001c-0f14-4309-a0b2-7ae817ecfb1e

import Definitions.hex_c1.hex_3a.Def_Formalism_AdmissibleDesigns_MemImageOfTensorSum
import Definitions.hex_cd.hex_be.Def_Formalism_AdmissibleDesigns_CohomZeroEquivContinuous
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont
import Definitions.hex_32.hex_49.Def_Formalism_AdmissibleDesigns_MemIntegralSpanIffImage
import Theorems.hex_a4.hex_fa.Thm_Formalism_MainNotions_N_KTate_thet_loc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_33.hex_f2.Thm_Formalism_MainNotions_N_KDim_rank_finQuot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.NG
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KTate
open Formalism.MainNotions.N.KHf
variable {O : Type} [CommRing O] [IsDomain O] {LL : Type} [Field LL] [TopologicalSpace LL]
  (e : FractionRing O ≃+* LL) {OL : Type} [CommRing OL] [IsDomain OL] [Algebra OL LL] {Qp : Type} [Field Qp]
  [Algebra Qp LL]
  {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  {K₀ Kk B BdR : Type} [Field K₀] [Field Kk]
    [Algebra Qp K₀] [Algebra Qp Kk] [Algebra K₀ Kk] [IsScalarTower Qp K₀ Kk]
    [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra Kk BdR] [IsScalarTower Qp Kk BdR]
    [IsScalarTower K₀ Kk BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ Kk B BdR)
  {V : Type} [AddCommGroup V] [Module (FractionRing O) V] [Module O V] [IsScalarTower O (FractionRing O) V]
  [FiniteDimensional (FractionRing O) V]
  (σ : O ≃+* OL) (hσ : ∀ c : O, algebraMap OL LL (σ c) = e (algebraMap O (FractionRing O) c))
  {n : Type} [Fintype n] (bV : Basis n (FractionRing O) V)
  {L : Type} [AddCommGroup L] [Module O L] (bL : Basis n O L) (iL : L →ₗ[O] V) (hb : ∀ j, iL (bL j) = bV j)
  (ρ : Representation O Γ V) (ι : G →* Γ) (hc : ∀ v : TrV e V, Continuous fun g => repL e ρ ι g v)
  (ρL : Representation O Γ L) (hiL : ∀ γ m, iL (ρL γ m) = ρ γ (iL m))
  [IsTopologicalRing LL] [IsFractionRing OL LL] [CompactSpace G]
include hσ hb hc hiL
namespace Formalism.MainNotions.N.KTate
theorem _root_.solution (hι : Function.Bijective ι) (hO : IsOpen (Set.range (algebraMap OL LL)))
    (hinj : Function.Injective iL) :
    Module.finrank O (↥(KFin.FfG ρL iL (finZ e PD ρ ι)) ⧸ Submodule.torsion O ↥(KFin.FfG ρL iL (finZ e PD ρ ι))) =
      Module.finrank LL (FiniteCohomology PD (repL e ρ ι)) := by
  haveI := thet_loc e PD σ hσ bV bL iL hb ρ ι hc ρL hiL (Qp := Qp) hι hO hinj
  have h1 : Module.finrank O (↥(KFin.FfG ρL iL (finZ e PD ρ ι)) ⧸ Submodule.torsion O ↥(KFin.FfG ρL iL (finZ e PD ρ ι))) =
      Module.finrank O ↥(KFin.FfG ρL iL (finZ e PD ρ ι)) := by
    unfold Module.finrank
    rw [rank_quotient_eq_of_le_torsion le_rfl]
  have h2 := IsLocalizedModule.finrank_eq (p := nonZeroDivisors O) (f := thet e PD iL ρ ι ρL hiL) le_rfl
  have h3 := IsLocalization.finrank_eq (S := FractionRing O) (p := nonZeroDivisors O) (N := QF e PD ρ ι) le_rfl
  have h4 : Module.finrank (FractionRing O) (QF e PD ρ ι) = Module.finrank LL (FiniteCohomology PD (repL e ρ ι)) := by
    unfold Module.finrank
    rw [KDim.rank_finQuot (e := e) (PD := PD) (ρ := ρ) (hι := hι)]
  rw [h1, ← h2, ← h3, h4]
end Formalism.MainNotions.N.KTate
