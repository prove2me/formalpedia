-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.root_height
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:27:40.038138+00:00
-- url     : https://prove2.me/submissions/80fdecba-788a-4e83-b4bd-76e8f006bd4e

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_42.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GradedDegreeFormulaStatement
import Definitions.hex_1f.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLabelBasesExistStatement
import Definitions.hex_15.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundGenericStatement
import Definitions.hex_f3.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundCharZeroStatement
import Definitions.hex_a6.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundOfFlagStatement
import Definitions.hex_5d.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianLineMetricBoundStatement
import Definitions.hex_69.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogCardQuotientBoundStatement
import Definitions.hex_08.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRatioProductFormulaStatement
import Definitions.hex_7b.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtComplexEmbeddingStatement
import Definitions.hex_99.hex_25.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtComplexEmbeddingStatement
import Definitions.hex_13.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelValueLiftStatement
import Definitions.hex_e7.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramDetNeZeroOfIndepStatement
import Definitions.hex_57.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLineDegreeFormula
import Theorems.hex_2e.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_one_label
import Theorems.hex_56.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_isSmoothHerm_dualLine
import Theorems.hex_5c.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_lineHt_dualLine
import Theorems.hex_ce.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_isDegOn_inl
import Theorems.hex_07.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_isDegOn_inr
import Theorems.hex_21.hex_07.Thm_GlobalTheory_T_flag_label_bases_exist
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt
open GroundTheory.Heights₂.Heights
namespace GlobalTheory.CompanionTheory.Ar.RootHt
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) [Fintype (CMType H)] (Fl : 𝔐.Flag) (h : LieMetric 𝔐.M y) (x : CMType H × Fin (D.p + D.q) → HermLine J) (e : CMType H × Fin (D.p + D.q) → Ω), (∀ r, IsSmoothHerm (x r)) → Fl.RootLines (fun r => (x r).a) e → ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L] (w : (Σ k, J k) → L) (z : Sp (𝓞 L) ⟶ 𝔐.X), CoordsAt 𝔐.ξ y (spMap (algebraMap (𝓞 L) L) ≫ z) w → ∀ (B : GroundTheory.Heights₂.Heights.HermitianBundle.{0} L) (MB : LieModel 𝔐.t.G z B.carrier) (A : FlagPair B (CMType H) D.p D.q), IsFibre (fun z v w c => c = h.ip z v w) z B MB → ((∀ τ i, IsSubFibre 𝔐.M (flagStep Ω (Fl.b (.inl τ)) i.val) z MB ((A.W τ).F i)) ∧ ∀ τ i, IsSubFibre 𝔐.M (flagStep Ω (Fl.b (.inr τ)) i.val) z MB ((A.S τ).F i)) → (∀ τ (i : Fin D.p), |Ht.lineHt (x (τ, Fin.castAdd D.q i)) L w - (A.W τ).grDeg i| ≤ C) ∧ ∀ τ (i : Fin D.q), |Ht.lineHt (x (τ, Fin.natAdd D.p i)) L w + (A.S τ).grDeg i.rev| ≤ C := by
  intro E _ _ _ H D l Xo c Y S Ω _ K _ J _ y 𝔐 _ Fl h x e hx hR
  obtain ⟨m, hm, hsw⟩ := GlobalTheory.T.flag_label_bases_exist E H D l Xo c Y S Ω K J y 𝔐 Fl
  haveI : Smooth 𝔐.t.G.hom := 𝔐.t.semi.smooth
  have hc : CharZero Ω := by
    haveI : CharZero c.F := inferInstance
    exact charZero_of_injective_ringHom 𝔐.cst.injective
  have hind : ∀ s, LinearIndependent Ω (Fl.b s) := by
    obtain ⟨c', u, _, _, _, h4, _⟩ := Fl.generic
    exact h4
  have hW : ∀ τ (i : Fin D.p), _ := fun τ i => one_label 𝔐.X Ω 𝔐.ξ K J y 𝔐.t.G 𝔐.Li 𝔐.M (𝔐.V (.inl τ)) D.p (Fl.b (.inl τ)) m i
    (e (τ, Fin.castAdd D.q i)) h (x (τ, Fin.castAdd D.q i)) hc 𝔐.all 𝔐.tie hm (hind _) (fun p => hsw (.inl τ) p)
    (isDegOn_inl Fl hR τ i) (hx _)
  have hS : ∀ τ (i : Fin D.q), _ := fun τ i => one_label 𝔐.X Ω 𝔐.ξ K J y 𝔐.t.G 𝔐.Li 𝔐.M (𝔐.V (.inr τ)) D.q (Fl.b (.inr τ)) m i.rev
    (e (τ, Fin.natAdd D.p i))⁻¹ h (dualLine (x (τ, Fin.natAdd D.p i))) hc 𝔐.all 𝔐.tie hm (hind _) (fun p => hsw (.inr τ) p)
    (isDegOn_inr Fl hR τ i) (isSmoothHerm_dualLine (hx _))
  choose CW hCW using hW
  choose CS hCS using hS
  refine ⟨∑ τ, ((∑ i, |CW τ i|) + ∑ i, |CS τ i|), ?_⟩
  intro L _ _ w z hw B MB A hfib hsub
  have hnn : ∀ τ, 0 ≤ (∑ i, |CW τ i|) + ∑ i, |CS τ i| := fun τ =>
    add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hτ : ∀ τ, (∑ i, |CW τ i|) + ∑ i, |CS τ i| ≤ ∑ τ, ((∑ i, |CW τ i|) + ∑ i, |CS τ i|) := fun τ =>
    Finset.single_le_sum (f := fun τ => (∑ i, |CW τ i|) + ∑ i, |CS τ i|) (fun τ _ => hnn τ) (Finset.mem_univ τ)
  constructor
  · intro τ i
    have := hCW τ i L w z hw B MB hfib (A.W τ) (hsub.1 τ)
    have h1 : |CW τ i| ≤ ∑ i, |CW τ i| :=
      Finset.single_le_sum (f := fun i => |CW τ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ i, |CS τ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    exact this.trans ((le_abs_self _).trans (h1.trans ((le_add_of_nonneg_right h2).trans (hτ τ))))
  · intro τ i
    have := hCS τ i L w z hw B MB hfib (A.S τ) (hsub.2 τ)
    rw [lineHt_dualLine, ← abs_neg] at this
    have e1 : -(-Ht.lineHt (x (τ, Fin.natAdd D.p i)) L w - (A.S τ).grDeg i.rev) =
      Ht.lineHt (x (τ, Fin.natAdd D.p i)) L w + (A.S τ).grDeg i.rev := by ring
    rw [e1] at this
    have h1 : |CS τ i| ≤ ∑ i, |CS τ i| :=
      Finset.single_le_sum (f := fun i => |CS τ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ i, |CW τ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    exact this.trans ((le_abs_self _).trans (h1.trans ((le_add_of_nonneg_left h2).trans (hτ τ))))
end GlobalTheory.CompanionTheory.Ar.RootHt
