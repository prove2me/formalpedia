-- Prove2me | solution 1 for GlobalTheory.AnisoCovol.covol_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T14:48:58.624867+00:00
-- url     : https://prove2.me/submissions/1dda770b-3e77-4b41-ba61-35bbe075a23d

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_32.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularSemisimpleUnitaryDataOfRegular
import Definitions.hex_68.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AnisotropicTorusFundamentalDomainFiniteMeasure
import Theorems.hex_87.hex_82.Thm_GlobalTheory_AnisoCovol_exists_compact_cover
import Theorems.hex_0d.hex_d7.Thm_GlobalTheory_AnisoCovol_measure_ne_top_of_cover
import Theorems.hex_a4.hex_5b.Thm_GlobalTheory_AnisoCovol_compactSpace_cent
import Theorems.hex_02.hex_33.Thm_GlobalTheory_AnisoCovol_countable_GQ
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_d3.hex_55.Thm_GlobalTheory_ConjLevi_RegularData_isRegular_of_isRegSS
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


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
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
open scoped TensorProduct Pointwise
noncomputable section
open GlobalTheory GlobalTheory.AnisoCovol
variable {D : D7} {V : HSp D}
variable {D : D7} (V : HSp D)
variable {D : D7} (V : HSp D)
variable {D : D7} (V : HSp D)
variable {D : D7}
namespace GlobalTheory.AnisoCovol
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms.RegularSemisimple → ∀ (D : D7) (V : HSp D) (γ : GF V), IsRegSS γ.1.1 → ∀ (k : ℕ) (Kf : Fin k → Type) [∀ i, Field (Kf i)] [∀ i, Algebra D.host.F (Kf i)], Nonempty (GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms.plusAlg D.sp.cm.sig V.gram γ.1.1 ≃ₐ[D.host.F] ∀ i, Kf i) → (∀ i, IsField (TensorProduct D.host.F (Kf i) D.host.E)) → ∀ (dt : Measure (cent (rat V γ))) [dt.IsHaarMeasure] (𝓣 : Set (cent (rat V γ))), IsFundamentalDomain ((GQ V).subgroupOf (cent (rat V γ))) 𝓣 dt → dt 𝓣 < ⊤ := by
  intro hR D V γ hγ k Kf _ _ he hf dt _ 𝓣 h𝓣
  have hreg := GlobalTheory.ConjLevi.RegularData.isRegular_of_isRegSS γ hγ
  have hc := (hR.2 D.host.F D.host.E (Fin V.rank) D.sp.cm.sig V.gram γ.1 hreg k Kf he).2 hf
  haveI := compactSpace_cent V γ hc
  haveI : LocallyCompactSpace (cent (rat V γ)) := (isClosed_cent (rat V γ)).locallyCompactSpace
  obtain ⟨K, hK, hcov⟩ := exists_compact_cover ((GQ V).subgroupOf (cent (rat V γ)))
  haveI := countable_GQ V
  haveI : Countable ((GQ V).subgroupOf (cent (rat V γ))) :=
    Function.Injective.countable (f := fun x : (GQ V).subgroupOf (cent (rat V γ)) => (⟨x.1.1, x.2⟩ : GQ V))
      fun a b h => by
        have e := Subtype.mk.inj h
        exact Subtype.ext (Subtype.ext e)
  exact lt_top_iff_ne_top.2 (measure_ne_top_of_cover _ hK hcov dt h𝓣)
end GlobalTheory.AnisoCovol
