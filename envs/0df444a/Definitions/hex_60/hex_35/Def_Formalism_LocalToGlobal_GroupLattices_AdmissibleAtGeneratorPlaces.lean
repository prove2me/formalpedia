-- Prove2me | Definitions.hex_60.hex_35.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleAtGeneratorPlaces
-- name    : Formalism_LocalToGlobal_GroupLattices_AdmissibleAtGeneratorPlaces
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:24:07.6023+00:00
-- url     : https://prove2.me/theorems/60350c23-604b-5bcc-a08f-b8a3eaf11869
-- title:
--   Admissible At Generator Places
-- statement:
--   Definitions and structural lemmas for Admissible At Generator Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/AdmissibleAtGeneratorPlaces.lean

import Definitions.hex_cb.hex_8d.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleOfInclusion
import Definitions.hex_61.hex_8f.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaj
import Theorems.hex_6a.hex_13.Thm_Formalism_BasicNotions_MemberForms_PtL_spec
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_f4.hex_7a.Thm_Formalism_MainNotions_WeightDegreeSizes_pair_core
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.G.Adm2InU
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions Formalism.MainNotions.WeightDegreeSizes
def TwistedPointIntegral (D : D7) (T : TwForms D) : Prop :=
  ∀ u μ, LocalQuadraticParts.UsedT D μ → μ ≠ D.what₂.mu0 → ∃ h : (T.fm u μ).PRat, (T.fm u μ).PtilIntegral h
def TwistedPeriodAdmissible (D : D7) (Dx : DivX D) (T : TwForms D) : Prop :=
  DGamDef D → ∀ u μ, LocalQuadraticParts.UsedT D μ → μ ≠ D.what₂.mu0 → ∀ x ∈ (T.fm u μ).ptLat.L, ∀ F ∈ (D.what₂.Mtilde μ).carrier, F ∈ D.what₂.V0 μ →
    ∃ y : D.what₂.LL, D.what₂.embLL y = (D.PTw u μ).period ((T.fm u μ).ptEmb x) ((D.eMtTw u μ).symm F) ∧
      ∀ w : D.what₂.places.Pl, D.what₂.places.resChar w ∉ Dx.Qp μ →
        y = 0 ∨ -ur D w (vDG D u w) ≤ (vAdd (D.plEq w) y : ℝ)
def TwistedColumnBoundAtT {D : D7} (Dx : DivX D) (T : TwForms D) (u : D.what₂.Word) : Prop :=
  ∀ w : D.what₂.places.Pl, D.what₂.places.resChar w = (D.mem u).A.T →
    ∀ μ, LocalQuadraticParts.UsedT D μ → μ ≠ D.what₂.mu0 → D.what₂.places.resChar w ∉ Dx.Qp μ → ∀ x ∈ LT.Nlam D u w,
      Formalism.MainNotions.WeilJacquetShalikaLaw.ColGeTw T u μ w x (-((D.R.m : ℝ) * EatT D u w))
def UsedTuplesBoundByConstant (D : D7) (L : SizeData₂ D) (EX : ErrX D) (C1 : ℝ) : Prop :=
  ∀ (i : Fin 2) w, LiftErrorLocal.Over D i w → ∀ u : D.what₂.Word, D.what₂.places.resChar w ≠ (D.mem u).A.T → ∀ μ : D.what₂.Tup, LocalQuadraticParts.UsedT D μ →
    ∀ φ ∈ DV.MramL D u, ∀ F ∈ (D.what₂.Mtilde μ).carrier, ∃ y : D.what₂.LL, D.what₂.embLL y = D.what₂.perCol u μ (D.jN u φ) F ∧
      (y = 0 ∨ -(∑ j ∈ LiftErrorLocal.lifts D, vNN EX i u j w) - C1 * LiftErrorLocal.errC D L ≤ LiftErrorLocal.vG D w y)
example {D : D7} {T : TwForms D} (h : TwistedChainIntegral D T) : TwistedPointIntegral D T := fun u μ _ hμ => h u μ hμ
example {D : D7} {Dx : DivX D} {T : TwForms D} (h : TwistedPeriodIntegral D Dx T) : TwistedPeriodAdmissible D Dx T := fun hD u μ _ hμ => h hD u μ hμ
example {D : D7} {Dx : DivX D} {T : TwForms D} {u : D.what₂.Word} (h : product_first_zeroth_parts.TupleChainSharpColumnValuation Dx T u) : TwistedColumnBoundAtT Dx T u :=
  fun w hw μ _ _ hQ x hx => h w hw μ hQ x hx
example {D : D7} {L : SizeData₂ D} {EX : ErrX D} {C1 C2 : ℝ} (h : LiftErrorLocal.PropositionCLatticeBound D L EX C1 C2) : UsedTuplesBoundByConstant D L EX C1 :=
  fun i w hi u hw μ _ φ hφ F hF => h.1 i w hi u hw μ φ hφ F hF
variable {D : D7} {L : SizeData₂ D}
example (h : ∀ u, ∃ hR : (D.fm u).PRat, (D.fm u).PtilIntegral hR) (hp0 : PeriodClassSumWeyl D) (hD : DGamDef D) : ∀ u (w : D.what₂.places.Pl),
    ∀ z ∈ locW D.what₂.places w ((D.fm u).lat D.R.m).L,
    ∀ F ∈ (D.what₂.Mtilde D.what₂.mu0).carrier, F ∈ D.what₂.V0 D.what₂.mu0 →
      ∃ y : D.what₂.LL, D.what₂.embLL y = (D.mem u).P.Ptil ((D.fm u).emb D.R.m z) ((D.eMt u).symm F) ∧
        (y = 0 ∨ -ur D w (vDG D u w) ≤ (vAdd (D.plEq w) y : ℝ)) := by
  intro u w z hz F hF hF0
  obtain ⟨hR, hI⟩ := h u
  let g : ((D.fm u).lat D.R.m).V →ₛₗ[D.what₂.embLL] ℂ :=
    ((((D.mem u).P.period.flip ((D.eMt u).symm F)).comp ((D.mem u).P.lowerMap.comp (D.mem u).P.evz))).comp ((D.fm u).emb D.R.m)
  refine pair_core D w _ g _ ?_ z hz
  intro x hx
  obtain ⟨y, hy, hv⟩ := hp0 hD u _ (hI x hx) F hF hF0
  refine ⟨y, ?_, hv w⟩
  rw [hy, (D.fm u).PtL_spec hR x]
  rfl
structure Adm2InU (𝒞 : FamClass) : Prop where
  pt0 : Closed 𝒞 fun Fm _ => ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (_ : Fm.x1 < x) (i : Fm.Ix x), ∀ u, product_first_zeroth_parts.Conclusion6 (Fm.D x i) u
  ptTw : Closed 𝒞 fun Fm _ => ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x), TwistedPointIntegral (Fm.D x i) (Fm.ex x hx i).tw
  per0 : Closed 𝒞 fun Fm _ => ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (_ : Fm.x1 < x) (i : Fm.Ix x), PeriodClassSumWeyl (Fm.D x i)
  perTw : Closed 𝒞 fun Fm _ => ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x),
    TwistedPeriodAdmissible (Fm.D x i) (Fm.X x i) (Fm.ex x hx i).tw
  serv : Closed 𝒞 fun Fm _ => WeilJacquetShalikaLaw.ServF Fm
  p10 : Closed 𝒞 fun Fm _ => ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x),
    ∀ u, product_first_zeroth_parts.Conclusion5Sharp (Fm.D x i) u ∧ TwistedColumnBoundAtT (Fm.X x i) (Fm.ex x hx i).tw u
  dgt : Closed 𝒞 fun Fm _ => ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (_ : Fm.x1 < x) (i : Fm.Ix x), LevelPrimeCoprimeStabiliser (Fm.D x i)
  atG : Closed 𝒞 fun Fm _ => ∃ C1 : ℝ,
    (∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, UsedTuplesBoundByConstant (Fm.D x i) (Fm.L x i) (Fm.ex x hx i).errX C1) ∧ familySizeBoundAtTypePrime Fm C1
end Formalism.L2.G.Adm2InU
end


