-- Prove2me | Definitions.hex_ac.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCountOfSetup
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCountOfSetup
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T05:48:57.596427+00:00
-- url     : https://prove2.me/theorems/ac5c8b50-96d2-42eb-8b51-7d65853c9eec
-- title:
--   Local Count Of Setup
-- statement:
--   Definitions and structural lemmas for Local Count Of Setup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalCountOfSetup.lean

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_ea.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteContinuousCocyclesLocalGaloisRep
import Definitions.hex_04.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCastPowNeZero
import Definitions.hex_42.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalGaloisRepInvariantsFromFractionRing
import Definitions.hex_4f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankDdRFinsum
import Definitions.hex_a4.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationLtOneIff
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceEmb
import Definitions.hex_82.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisEmbeddingCount
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongOfCongOnFixed
import Definitions.hex_e5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralNormLe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ee.hex_0f.Thm_GlobalTheory_EmbInj_exists_frac
import Theorems.hex_aa.hex_7f.Thm_GlobalTheory_EmbInj_toLL_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
namespace GlobalTheory.LocalConditionCount
section Algebra
end Algebra
section Local
open Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O : Type} [CommRing O] [IsDomain O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (Bw : LocBridge l E Ω Gw O)
theorem isFractionRing_LL : letI := Bw.toLL.toAlgebra; IsFractionRing O ↥Bw.LL.1 := by
  letI := Bw.toLL.toAlgebra
  haveI : FaithfulSMul O ↥Bw.LL.1 :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (GlobalTheory.EmbInj.toLL_inj Bw)
  refine IsFractionRing.of_field O _ fun x => ?_
  obtain ⟨n, d, hd, hf⟩ := GlobalTheory.EmbInj.exists_frac Bw x
  refine ⟨n, d, ?_⟩
  have hd' : Bw.toLL d ≠ 0 := (map_ne_zero_iff _ (GlobalTheory.EmbInj.toLL_inj Bw)).2 hd
  change x = Bw.toLL _ / Bw.toLL _
  rw [← hf, mul_div_cancel_left₀ _ hd']
end Local
section Global
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (bkP : BKPh X) (i : X.Tw)
abbrev Emb : Type := Σ u : placesOver D.host.E (X.l i), EmbV bkP i u.1 u.2
def fracEquiv (v : PlE D.host) (hv : v ∈ placesOver D.host.E (X.l i)) :
    FractionRing (X.O0 i) ≃+* ↥(bkP.br i v hv).LL.1 :=
  letI := (bkP.br i v hv).toLL.toAlgebra
  haveI := isFractionRing_LL (bkP.br i v hv)
  IsFractionRing.ringEquivOfRingEquiv (RingEquiv.refl (X.O0 i))
def embOf (x : Emb bkP i) : D.host.E →+* FractionRing (X.O0 i) :=
  ((fracEquiv bkP i x.1.1 x.1.2).symm.toRingHom.comp (AlgHom.toRingHom x.2)).comp
    (((bkP.br i x.1.1 x.1.2).j.comp (algebraMap D.host.E N.Om)).codRestrict
      (bkP.br i x.1.1 x.1.2).Kw.1 (bkP.br i x.1.1 x.1.2).j_E)
variable (s : X.Sig i)
def h1fDim (u : placesOver D.host.E (X.l i)) : ℕ :=
  Module.finrank ↥(bkP.br i u.1 u.2).LL.1 (Formalism.WeaklyAdmissibleFiltrations.FiniteCohomology (PDv bkP i u.1 u.2) (repV bkP i u.1 u.2 (Tgl i s)))
end Global
end GlobalTheory.LocalConditionCount


