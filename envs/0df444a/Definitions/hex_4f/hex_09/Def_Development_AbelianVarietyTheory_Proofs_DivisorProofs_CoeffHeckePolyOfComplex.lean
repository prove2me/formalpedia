-- Prove2me | Definitions.hex_4f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffHeckePolyOfComplex
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffHeckePolyOfComplex
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T10:06:37.052893+00:00
-- url     : https://prove2.me/theorems/4f092952-8415-521d-be1a-6ac3f0d6c30f
-- title:
--   Coeff Hecke Poly Of Complex
-- statement:
--   Definitions and structural lemmas for Coeff Hecke Poly Of Complex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffHeckePolyOfComplex.lean

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_03.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DcOpCommOfCommute
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_91.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetSumFundamentalDomain
import Definitions.hex_78.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicativeInnerProductModel
import Definitions.hex_7b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeElementComponentMemStandardDoubleCoset
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAntiStatement
import Definitions.hex_ce.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlacesStatement
import Definitions.hex_ae.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermitiStatement
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f2.hex_7d.Thm_GlobalTheory_DoubleCosetComm_dcOp_comm_and_card
import Theorems.hex_4a.hex_69.Thm_GlobalTheory_HeckeParts_RInv_one
import Theorems.hex_d0.hex_1a.Thm_GlobalTheory_HeckeParts_Splits_self
import Theorems.hex_63.hex_cf.Thm_GlobalTheory_T_involution_spherical_hecke_anti
import Theorems.hex_29.hex_22.Thm_GlobalTheory_T_level_hyperspecial_trivialCharacter_splits_off_places
import Theorems.hex_5f.hex_71.Thm_GlobalTheory_T_supported_subgroup_split_commute_primeIdempotents
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.NTheta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Bridge Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HeckeParts
variable {D : D7} {V : HSp D}
section Tr
variable {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {κ : GA D V}
variable {S : D.what₂.Tau → SPar} {M : DSModel V S}
end Tr
section Loc
variable {β : GL (Fin V.rank) (Lev.EAf D)} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {N : ℕ}
  {L : LevDat D.host.E ℂ V.rank}
def OffLevel (L : LevDat D.host.E ℂ V.rank) (N : ℕ) (P : Pl D.host.E) : Prop :=
  Formalism.HermitianLatticesTheory.conjIdeal (K := D.host.E) P.asIdeal ≠ P.asIdeal ∧ ((N : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal ∧
    ∀ PP, PP ∈ L.Pg ∨ PP ∈ L.Q → PP ≠ P ∧ ¬ IsConjPl PP P
def LocRep (J : Subgroup (GA D V)) (P : Pl D.host.E) (x : GA D V) (A : Finset (GA D V)) : Prop :=
  (∃ e, IsIdemAt e P ∧ SuppAt e V x ∧ ∀ a ∈ A, SuppAt e V a) ∧ IsDC J x A
theorem levG_le_flag : levG V β L ≤ levG V β (flagL L) := fun _ h => ⟨h.1, h.2.1, Subgroup.mem_top _⟩
theorem idem_unique (V : HSp D) {P : Pl D.host.E} {e e' : Formalism.L2.Theta.AE D} (he : IsIdemAt e P) (he' : IsIdemAt e' P) : e' = e :=
  (((GlobalTheory.T.supported_subgroup_split_commute_primeIdempotents V).2.2.1 P e _ (Or.inl ⟨he, rfl⟩)).2.2.2.1 e' _ (Or.inl ⟨he', rfl⟩)).1
theorem loc_package (hβ : IsBaseFrame V β Λ N) {P : Pl D.host.E} (hP : OffLevel L N P) {e : Formalism.L2.Theta.AE D}
    (he : IsIdemAt e P) : ∃ Lp : Subgroup (GA D V), (∀ g, g ∈ Lp ↔ SuppAt e V g) ∧ (∀ g ∈ Lp, g ∈ GfC V) ∧
      Splits (levG V β (flagL L)) (levG V β L) Lp ∧
      ∀ g, g ∈ locPart V (KsphC V ∅) e ↔ g ∈ levG V β L ∧ g ∈ Lp := by
  have hpi : IsPrimeIdem P e (e + cA D e) := Or.inl ⟨he, rfl⟩
  obtain ⟨hf, hc, hfin, -⟩ := (GlobalTheory.T.supported_subgroup_split_commute_primeIdempotents V).2.2.1 P e _ hpi
  obtain ⟨⟨Lp, hLp⟩, -, hcomm⟩ := (GlobalTheory.T.supported_subgroup_split_commute_primeIdempotents V).1 _ hf hc
  obtain ⟨hJ, -, -⟩ := (GlobalTheory.T.level_hyperspecial_trivialCharacter_splits_off_places V β Λ N L hβ).2 P e _ hpi hP.2.1 hP.2.2
  obtain ⟨hQ, -, hs⟩ := (GlobalTheory.T.level_hyperspecial_trivialCharacter_splits_off_places V β Λ N (flagL L) hβ).2 P e _ hpi hP.2.1 hP.2.2
  refine ⟨Lp, hLp, fun g hg => hfin g ((hLp g).1 hg), fun κ hκ => ?_, fun g => ?_⟩
  · obtain ⟨k₁, h₁, k₂, -, s₁, s₂, rfl⟩ := hs κ hκ
    exact ⟨k₁, (hJ _ s₁).2 ((hQ _ s₁).1 h₁), k₂, (hLp _).2 s₁, rfl, fun l hl =>
      (hcomm _ l k₂ (by rw [mul_sub, hf, mul_one, sub_self]) ((hLp l).1 hl) s₂).symm⟩
  · exact ⟨fun h => ⟨(hJ g h.2).2 h.1, (hLp g).2 h.2⟩, fun h => ⟨(hJ g ((hLp g).1 h.2)).1 h.1, (hLp g).1 h.2⟩⟩
theorem comm_card (hβ : IsBaseFrame V β Λ N) {P : Pl D.host.E} (hP : OffLevel L N P) {e : Formalism.L2.Theta.AE D}
    (he : IsIdemAt e P) {x y : GA D V} {A B A' : Finset (GA D V)} (hA : ∀ a ∈ A, SuppAt e V a) (hB : ∀ a ∈ B, SuppAt e V a)
    (hA' : ∀ a ∈ A', SuppAt e V a) (dA : IsDC (levG V β L) x A) (dB : IsDC (levG V β L) y B)
    (dA' : IsDC (levG V β L) x⁻¹ A') {F : GA D V → ℂ} (hF : RInv (levG V β L) F) :
    dcOp A (dcOp B F) = dcOp B (dcOp A F) ∧ A.card = A'.card := by
  obtain ⟨Lp, hLp, -, hs, hK⟩ := loc_package hβ hP he
  obtain ⟨θ, t1, t2, t3, t4, t5⟩ := (GlobalTheory.T.involution_spherical_hecke_anti V P e he).1
  refine GlobalTheory.DoubleCosetComm.dcOp_comm_and_card (levG V β L) Lp 1 x y A B A' F (hs.self levG_le_flag) (fun _ _ => rfl)
    ⟨θ, fun g hg => (hLp _).2 (t1 g ((hLp g).1 hg)), fun a ha b hb => t2 a b ((hLp a).1 ha) ((hLp b).1 hb),
      fun a ha => t3 a ((hLp a).1 ha), fun k hk => ?_, fun g hg => ?_⟩
    (fun a ha => (hLp a).2 (hA a ha)) (fun a ha => (hLp a).2 (hB a ha)) (fun a ha => (hLp a).2 (hA' a ha)) dA dB dA' hF.one
  · exact ((hK _).1 ⟨t4 k ((hK k).2 hk), t1 k ((hLp k).1 hk.2)⟩).1
  · obtain ⟨a, ha, b, hb, e⟩ := t5 g ((hLp g).1 hg)
    exact ⟨a, (hK a).1 ha, b, (hK b).1 hb, e⟩
theorem LocRep.card (hβ : IsBaseFrame V β Λ N) {P : Pl D.host.E} (hP : OffLevel L N P) {x : GA D V} {A A' : Finset (GA D V)}
    (h : LocRep (levG V β L) P x A) (h' : LocRep (levG V β L) P x⁻¹ A') : A.card = A'.card := by
  obtain ⟨⟨e, he, -, hA⟩, hd⟩ := h
  obtain ⟨⟨e', he', -, hA'⟩, hd'⟩ := h'
  obtain rfl := idem_unique V he he'
  exact (comm_card hβ hP he hA hA hA' hd hd hd' (F := 0) fun _ _ _ => rfl).2
end Loc
section Model
variable {β : GL (Fin V.rank) (Lev.EAf D)} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {N : ℕ}
  {L : LevDat D.host.E ℂ V.rank} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)}
  {S : D.what₂.Tau → SPar} {M : DSModel V S}
variable {μ : Measure (GA D V)} {𝓕 : Set (GA D V)} {HM : HMod (MMap M)} {U : Submodule ℂ (MMap M)} {c : ℂ}
variable {Pl0 : Type} {ok : Set Pl0} {pl : Pl0 → Pl D.host.E} {q : Pl0 → ℕ}
end Model
section Parts
variable {β : GL (Fin V.rank) (Lev.EAf D)} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {N : ℕ}
  {L : LevDat D.host.E ℂ V.rank} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)}
  {S : D.what₂.Tau → SPar} {M : DSModel V S}
  {μ : Measure (GA D V)} {𝓕 : Set (GA D V)} {HM : HMod (MMap M)} {U : Submodule ℂ (MMap M)} {c : ℂ}
  {Pl0 : Type} {ok : Set Pl0} {pl : Pl0 → Pl D.host.E} {q : Pl0 → ℕ}
variable (hβ : IsBaseFrame V β Λ N) (hok : ∀ P ∈ ok, OffLevel L N (pl P))
  (hχ : ∀ k ∈ levG V β L, levChi V β L k = 1) (hμ : μ.IsHaarMeasure) (h𝓕 : IsFundamentalDomain (GQ V) 𝓕 μ)
  (h : HM.Is U fun T T' => c * ipM M μ 𝓕 T T') (hU : U ≤ Mult θ M (levS V β L) (levChi V β L))
  (hst : ∀ P ∈ ok, ∀ x A, LocRep (levG V β L) (pl P) x A → ∀ T ∈ U, heckeOn M A T ∈ U) (hq : ∀ P ∈ ok, q P ≠ 0)
include hβ hok hχ hμ h𝓕 h hU hst hq
end Parts
end GlobalTheory.HeckeParts
end


