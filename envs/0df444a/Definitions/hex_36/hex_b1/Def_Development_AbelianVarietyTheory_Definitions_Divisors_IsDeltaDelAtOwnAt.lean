-- Prove2me | Definitions.hex_36.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDeltaDelAtOwnAt
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_IsDeltaDelAtOwnAt
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T01:36:16.911026+00:00
-- url     : https://prove2.me/theorems/36b1120a-c5c2-56cf-aff3-c2a57bc9642d
-- title:
--   Is Delta Del At Own At
-- statement:
--   Definitions and structural lemmas for Is Delta Del At Own At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsDeltaDelAtOwnAt.lean

import Mathlib
import Definitions.hex_7f.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RealisedChainTorusEq
import Definitions.hex_0e.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_NormComparisonConstants
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_d4.hex_19.Thm_GlobalTheory_ThetaBundleSym_HasFactor_level
import Theorems.hex_4f.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_DVR_n4
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory.RunJoin GlobalTheory.RunIn GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.RealIndexBound GlobalTheory.OnTies
namespace GlobalTheory.BigOn
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
structure CoreTies (L : SizeData₂ D) (EX : ErrX D) (J : CoreJ D) [Algebra J.Q.c.F D.what₂.LL] (R : RealDat D A J.Q.c.F) : Prop where
  laws : LawsCore J.toCore
  canon : J.Q.Canon
  rank : ∀ j, 1 ≤ (J.Q.Dw j).p + (J.Q.Dw j).q
  halfEX : HalfEX J.toCore EX
  field₁ : FieldOK0 D D.host.pde
  field₂ : FieldOK0 D D.host.pde'
  small : FieldSmall D L
  level : J.Q.l.Mb = ∏ PP ∈ R.Pg, PP.asIdeal
  oneHalf : ∃ Pk : ℕ → HeightOneSpectrum (𝓞 D.host.K), ∀ v ∈ R.twPl, ((ownAt D v : ℕ) : 𝓞 D.host.K) ∈ (Pk (ownAt D v)).asIdeal ∧
    ∀ PP ∈ placesOver R (R.mu v) (ownAt D v),
      (Pk (ownAt D v)).asIdeal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) ≤ PP.asIdeal
  delVal : ∀ x, ((R.C.del.1 x : ℂˣ) : ℂ) ∈ FO D
  delVal' : ∀ x, ((R.C.del'.1 x : ℂˣ) : ℂ) ∈ FO D
def OwnPin {J : CoreJ D} (r : TwoRuns J G) : Prop :=
  ∀ v (j n : ℕ), InR D j → ((r.used v).full.dδ j n).pd = ownAt D v
def PageNum {L : SizeData₂ D} {Pm : ParameterChoice' D L} (Tp : ParamsT D L Pm) (x₁ : ℝ) : Prop :=
  SizesAt L ∧ Pm.CnW = 10 ∧ (∀ i, Real.log (D.host.g i) ≤ 9 * L.sc.L + 1) ∧ 1000 ≤ Tp.CP ∧ Tp.CP ^ 20 ≤ zBase L ∧ x₁ ≤ L.sc.x
def RunsHold {L : SizeData₂ D} {Pm : ParameterChoice' D L} (Tp : ParamsT D L Pm) (hK : DV.KapDef D) (EX : ErrX D) (CK : ℝ) {J : CoreJ D}
    (r : TwoRuns J G) : Prop :=
  ∀ v (h : LawsP (r.used v).full.toTop) (hinj : Function.Injective D.what₂.OtoLL) (j : ℕ) (hj : InR D j),
    HypC L (recPJ h j hj) ⟨CK, 20, Tp.CP, Tp.eP, Tp.CP, Tp.eP, 7⟩ Tp.CP Tp.eP 7 0 L.Ct
        (scalOfP (recB h.toLawsCore) hinj EX (ownAt D v) (kaR Tp hK j) (lR Tp hK j) (fR Tp hK j) Tp.TO) (kaR Tp hK j) (lR Tp hK j)
        (fR Tp hK j) Tp.TO Tp.nP Tp.nWn (LevelStarExponents.h0 L - 4) (nusR h j (lR Tp hK j)) ∧
      Concl (recPJ h j hj) (scalOfP (recB h.toLawsCore) hinj EX (ownAt D v) (kaR Tp hK j) (lR Tp hK j) (fR Tp hK j) Tp.TO)
        (kaR Tp hK j) (lR Tp hK j) (fR Tp hK j) Tp.TO (nusR h j (lR Tp hK j))
        ((recPJ h j hj).rk (kaR Tp hK j) ((recB h.toLawsCore).Mlat j (kaR Tp hK j)) * D.R.f * D.R.m * L.sc.b * L.de2)
namespace CoreTies
variable {L : SizeData₂ D} {EX : ErrX D} {J : CoreJ D} [Algebra J.Q.c.F D.what₂.LL] {R : RealDat D A J.Q.c.F}
end CoreTies
example {L : SizeData₂ D} {Pm : ParameterChoice' D L} (Tp : ParamsT D L Pm) : ¬ PageNum Tp (L.sc.x + 1) := fun h => by
  linarith [h.2.2.2.2.2]
example (C : Formalism.L2.Host.CharFrame D) : C.delAt D.host.pde' = C.del := if_neg D.host.pde_ne.symm
example {x : ℝ} (h : RecOK D x) : ∃ (L : SizeData₂ D) (Pm : ParameterChoice' D L) (Tp : ParamsT D L Pm), PageNum Tp x ∧ FieldSmall D L := by
  obtain ⟨L, Pm, Tp, -, n2, n3, n4, n5, n6, n7, n8⟩ := h.num
  exact ⟨L, Pm, Tp, ⟨n2, n3, n4, n5, n6, n7⟩, n8⟩
end GlobalTheory.BigOn
end


