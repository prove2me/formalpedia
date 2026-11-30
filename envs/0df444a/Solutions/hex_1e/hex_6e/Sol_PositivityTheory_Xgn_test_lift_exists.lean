-- Prove2me | solution 1 for PositivityTheory.Xgn.test_lift_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:33:39.643654+00:00
-- url     : https://prove2.me/submissions/9f515d69-5849-468c-8e07-d5c3988535fb

import Mathlib
import Definitions.hex_5e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FromNAdd
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_4c.hex_0d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharacterDataBaseChange
import Definitions.hex_06.hex_9f.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TestLiftExists
import Theorems.hex_25.hex_52.Thm_PositivityTheory_Xgn_TestLift_graph_bc
import Theorems.hex_8c.hex_68.Thm_PositivityTheory_Xgn_TestLift_exists_lift
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_8d.hex_09.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_exists_lift
import Theorems.hex_a6.hex_71.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_span_std
import Theorems.hex_13.hex_dd.Thm_PositivityTheory_Xgn_character_data_base_change
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O₀ : Type) [CommRing O₀] (β : O₀ →+* c.F) (Y : Model Xo c β) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] [DecidableEq K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (d : ℕ), IsArithVar (mCoordIdeal y) (d + 1) → 0 < D.p + D.q → ∀ (p : ℕ) [Fact p.Prime], p ∈ S → HT.HTFree 𝔐 p → p ≠ 2 → ¬ (p : ℤ) ∣ NumberField.discr E → ∀ (b : ∀ t, Fin (labelRk D t) → 𝔐.Li), (∀ t, LinearIndependent Ω (b t) ∧ Submodule.span Ω (Set.range (b t)) = 𝔐.Vgen t) → ∀ φ : Equiv.Perm (CMType H ⊕ CMType H), IsFrobLabels c p φ → ∀ (A : Type) [CommRing A] [Algebra A Ω] [IsIntegralClosure A ℤ Ω] (m : Ideal A) [m.IsPrime], (p : A) ∈ m → ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra A O] [IsLocalization.AtPrime O m] [Algebra O Ω] [IsScalarTower A O Ω], ∀ (t₀ : CMType H ⊕ CMType H) (Sg : Type) [Fintype Sg] (e : Sg → CMType H ⊕ CMType H) (φ' : Equiv.Perm Sg) (F : Type) [Field F] [Fintype F] [CharP F p] (pq : (𝓞 E ⧸ Ideal.span {(p : 𝓞 E)}) →+* F) (sc : F →+ (𝓞 E ⧸ Ideal.span {(p : 𝓞 E)})) (w : O) (σ : Sg → F →+* IsLocalRing.ResidueField O), IsOrbit O 𝔐 p φ t₀ e φ' pq w σ → IsSec pq sc → ∀ (G : GenTors 𝔐 p) (c' : ∀ k, J k), mseg y c' ≠ 0 → ∀ (P : ChartPack G O c') (i : ∀ τ, (Fin (labelRk D (e τ)) → Ω) →ₗ[Ω] (Fin (D.p + D.q) → Ω)), (∀ τ : Sg, SeqHyp (CR O y c') (algebraMap O Ω w) (coordLat O y (𝔐.HT p (e τ)) (b (e τ)) c') (dotDual (CR O y c') (coordLat O y (𝔐.HT p (e τ).swap) (b (e τ).swap) c')) (i τ) (qMap P (b (e τ).swap)) ∧ ∀ σE : E →+* Ω, (∀ a : 𝓞 E, σE (a : E) = 𝔐.emb (e τ) a) → DualSeq P σE (𝔐.R p - 2) (coordLat O y (𝔐.HT p (e τ)) (b (e τ)) c') (b (e τ)) (i τ)) → (chartD e b pq sc w P i).Base (CR O y c') p (algebraMap O Ω w) → ∀ (C : Type) [Field C] [Algebra O C] [Algebra Ω C] [IsScalarTower O Ω C] (RC : Subalgebra O C), IsTestPt p (CR O y c') RC → ∀ χ : Sg → F →*₀ C, (∀ τ a (o : O), IsLocalRing.residue O o = σ τ a → χ τ a - algebraMap O C o ∈ RC ∧ ∀ u ∈ RC, u * (χ τ a - algebraMap O C o) ≠ 1) → ∀ τ, ∃ hb : ((Fin (labelRk D (e τ)) → C) →ₗ[C] (Fin (D.p + D.q) → C)), Function.Injective hb ∧ LinearMap.range hb = LinearMap.ker (GlobalTheory.CompanionTheory.Ar.Num.FamEx.TestPt.bcLin C (qMap P (b (e τ).swap))) ∧ (stdLat RC _).map (GlobalTheory.CompanionTheory.Ar.Num.FamEx.TestPt.bcLin C (qMap P (b (e τ).swap))).toAddMonoidHom = ((chartD e b pq sc w P i).bc RC).omHT τ ∧ (stdLat RC _).comap hb.toAddMonoidHom = ((chartD e b pq sc w P i).bc RC).W τ ∧ (∀ b' c'', (b', c'') ∈ ((chartD e b pq sc w P i).bc RC).Del τ ↔ (algebraMap O C w) • b' ∈ stdLat RC _ ∧ c'' - (GlobalTheory.CompanionTheory.Ar.Num.FamEx.TestPt.bcLin C (qMap P (b (e τ).swap))) b' ∈ ((chartD e b pq sc w P i).bc RC).omHT τ) ∧ (∀ a b', (a, b') ∈ ((chartD e b pq sc w P i).bc RC).Gam τ ↔ (algebraMap O C w) • a ∈ ((chartD e b pq sc w P i).bc RC).W τ ∧ b' - hb a ∈ stdLat RC _) ∧ ∀ a ∈ ((chartD e b pq sc w P i).bc RC).W τ, hb a - GlobalTheory.CompanionTheory.Ar.Num.FamEx.TestPt.bcLin C (i τ) a ∈ mulLat (algebraMap O C w) (stdLat RC _) := by
  classical
  intro E _ _ _ H D l Xo c O₀ _ β Y S Ω _ K _ _ J _ y 𝔐 d _ _ p hp _ _ _ _ b _ φ _ A _ _ _ m _ _ O _ _ _ _ _ _ _
    t₀ Sg _ e φ' F _ _ _ pq sc w σ horb _ G c' _ P i _ hbase C _ _ _ _ RC htest χ _ τ
  obtain ⟨-, -, -, -, -, -, ⟨hp0, ⟨u, hu, hwu⟩, -⟩, -⟩ := horb
  obtain ⟨-, ⟨v, hv, hvp⟩, -, hR⟩ := htest
  have hp2 := hp.out.two_le
  have hpΩ : (p : Ω) ≠ 0 := by
    intro h
    have hA : (p : A) = 0 := IsIntegralClosure.algebraMap_injective A ℤ Ω (by simpa using h)
    apply hp0
    rw [← map_natCast (algebraMap A O), hA, map_zero]
  obtain ⟨u', hu'⟩ := hu.exists_left_inv
  have hpw : (p : O) = (u' * w ^ (p - 2)) * w := by
    have : p - 1 = p - 2 + 1 := by omega
    rw [_root_.mul_assoc, ← pow_succ, ← this, hwu, ← _root_.mul_assoc, hu', _root_.one_mul]
  have hpwΩ : (p : Ω) = algebraMap O Ω (u' * w ^ (p - 2)) * algebraMap O Ω w := by
    rw [← map_mul, ← hpw, map_natCast]
  have hw0 : algebraMap O Ω w ≠ 0 := by
    intro h
    rw [h, mul_zero] at hpwΩ
    exact hpΩ hpwΩ
  have hcd : CharData (CR O y c') p (algebraMap O Ω w) (fun (_ : Sg) (a : F) => if a = 0 then (0 : Ω) else 1) := by
    refine ⟨hpΩ, Subalgebra.algebraMap_mem _ _, ⟨_, Subalgebra.algebraMap_mem _ _, hpwΩ⟩, zero_ne_one,
      fun _ => ⟨by simp, by simp, fun a => ?_⟩⟩
    dsimp only
    split_ifs
    · exact zero_mem _
    · exact one_mem _
  have hB := (PositivityTheory.Xgn.character_data_base_change _ _ p _ _ hcd hbase C RC hR).2
  have hwC : algebraMap Ω C (algebraMap O Ω w) = algebraMap O C w := (IsScalarTower.algebraMap_apply _ _ _ _).symm
  have hwC0 : algebraMap O C w ≠ 0 := by
    rw [← hwC]
    simpa using hw0
  have hvw : v (algebraMap O C w) < 1 := by
    by_contra hge
    have h1 : 1 ≤ v (algebraMap O C w) ^ (p - 1) := one_le_pow₀ (not_lt.1 hge)
    rw [← map_pow, ← map_pow, hwu, map_mul, map_mul, map_natCast] at h1
    exact absurd (mul_lt_one_of_nonneg_of_lt_one_right ((hv _).1 (RC.algebraMap_mem u)) zero_le hvp)
      (not_lt.2 h1)
  have hstd := PositivityTheory.Xgn.LocallyFreeLatticeSpans.span_std RC (CR O y c') hR (Fin (D.p + D.q))
  have hDel : ∀ b' c'', (b', c'') ∈ ((chartD e b pq sc w P i).bc RC).Del τ ↔
      (algebraMap O C w) • b' ∈ stdLat RC _ ∧ c'' - (GlobalTheory.CompanionTheory.Ar.Num.FamEx.TestPt.bcLin C (qMap P (b (e τ).swap))) b' ∈
        ((chartD e b pq sc w P i).bc RC).omHT τ := fun b' c'' => by
    rw [← hstd, ← hwC]
    exact PositivityTheory.Xgn.TestLift.graph_bc RC hw0 _ _ _ _ (fun _ => Iff.rfl) b' c''
  have hGam : ∀ a b', (a, b') ∈ ((chartD e b pq sc w P i).bc RC).Gam τ ↔
      (algebraMap O C w) • a ∈ ((chartD e b pq sc w P i).bc RC).W τ ∧
        b' - GlobalTheory.CompanionTheory.Ar.Num.FamEx.TestPt.bcLin C (i τ) a ∈ stdLat RC _ := fun a b' => by
    rw [← hstd, ← hwC]
    exact PositivityTheory.Xgn.TestLift.graph_bc RC hw0 _ _ _ _ (fun _ => Iff.rfl) a b'
  have hrs : labelRk D (e τ) + labelRk D (e τ).swap = D.p + D.q := by
    rcases e τ with t | t
    · rfl
    · exact Nat.add_comm _ _
  rw [hwC] at hB
  obtain ⟨hb, h1, h2, h3, h4, h5, h6⟩ := PositivityTheory.Xgn.TestLift.exists_lift hv hvw hwC0 hrs
    (hB.free τ).2.1 (hB.free τ).2.2.2 (GlobalTheory.CompanionTheory.Ar.Num.FamEx.TestPt.bcLin C (i τ))
    (GlobalTheory.CompanionTheory.Ar.Num.FamEx.TestPt.bcLin C (qMap P (b (e τ).swap)))
    (fun a => by rw [← hGam]; exact (hB.gam τ).2.2 a)
    (fun z => by simp only [← hDel]; exact (hB.del τ).2.1 z)
    (fun z => by simp only [← hDel, ← hGam]; exact (hB.del τ).2.2.2 z)
  refine ⟨hb, h1, h2, h3, h4, hDel, fun a b' => ?_, h6⟩
  rw [hGam]
  refine and_congr_right fun ha => ⟨fun h => ?_, fun h => ?_⟩
  · simpa only [sub_sub_sub_cancel_right] using AddSubgroup.sub_mem _ h (h5 a ha)
  · simpa only [sub_add_sub_cancel] using AddSubgroup.add_mem _ h (h5 a ha)
end PositivityTheory.Xgn
