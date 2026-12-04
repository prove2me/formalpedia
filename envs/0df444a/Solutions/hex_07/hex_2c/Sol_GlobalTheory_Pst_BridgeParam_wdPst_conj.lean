-- Prove2me | solution 1 for GlobalTheory.Pst.BridgeParam.wdPst_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:01:15.248308+00:00
-- url     : https://prove2.me/submissions/cb4b5250-6450-4aec-83e3-7b6d83ecd45b

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_40.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIndepBridge
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie
import Definitions.hex_d0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPotentiallySemistableCoefficientFieldEnlarge
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamAboveLIndependentLocalEmbedding
import Theorems.hex_db.hex_1d.Thm_GlobalTheory_Pst_BridgeParam_wdPst_eq_of_map
import Theorems.hex_9b.hex_21.Thm_GlobalTheory_Pst_BridgeParam_exists_map_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
open GlobalTheory.WeilDeligne TensorProduct Module Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.BridgeParam
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ)
  {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
  {O O' : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  [CommRing O'] [Algebra ℤ_[l] O'] [TopologicalSpace O']
  (B : LocBridge l E Ω (Dec (F := E) A) O) (B' : LocBridge l E Ω (Dec (F := E) A) O')
  (h : IsPlaceOver A w) (hj : Induces B) (hj' : Induces B')
namespace GlobalTheory.Pst.BridgeParam
theorem _root_.solution {L : FinExt l} {V : Type} [AddCommGroup V] [Module ↥L.1 V] [Module ℚ_[l] V]
    [IsScalarTower ℚ_[l] ↥L.1 V] [FiniteDimensional ↥L.1 V]
    {ρ : Representation ↥L.1 ↥(GK B.Kw) V} {ρ' : Representation ↥L.1 ↥(GK B'.Kw) V} {g : GQ l}
    (hg : ∀ x, g (B.j x) = B'.j x) (hK : ∀ x, x ∈ B.Kw.1 ↔ g x ∈ B'.Kw.1)
    (hρ : ∀ (k : ↥(GK B.Kw)) (k' : ↥(GK B'.Kw)), (k' : GQ l) = g * k * g⁻¹ → ρ' k' = ρ k)
    (hV : IsPst P ρ) (hV' : IsPst P ρ') : wdPst P ι B h hj ρ = wdPst P ι B' h hj' ρ' := by
  haveI := hV.finite
  haveI := hV'.finite
  obtain ⟨S, a, ha, hs, h1, h2, h3⟩ := exists_map_conj P B B' h hg hK hρ
  refine wdPst_eq_of_map P ι B B' h hj hj' hV hV' rfl (RingHom.id _) (fun _ => rfl) S.toAddMonoidHom
    (fun a x => S.map_smul a x) h1 h2 a ha h3 fun y => ?_
  obtain ⟨x, rfl⟩ := hs y
  exact Submodule.subset_span ⟨x, rfl⟩
end GlobalTheory.Pst.BridgeParam
