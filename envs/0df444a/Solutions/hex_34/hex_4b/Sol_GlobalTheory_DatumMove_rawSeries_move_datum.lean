-- Prove2me | solution 1 for GlobalTheory.DatumMove.rawSeries_move_datum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:42:37.544136+00:00
-- url     : https://prove2.me/submissions/e3c69549-e049-4aeb-9cc6-169b3769b641

import Mathlib
import Definitions.hex_5b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaChangeOfRepRootOfUnityOfChartIndependence
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartIndependenceUnconditional
import Definitions.hex_ca.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixDetNotMem
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_37.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFormsFiniteDimensionalOf
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RawSeriesMoveDatum
import Theorems.hex_37.hex_3c.Thm_GlobalTheory_DatumMove_bar_mem_Mfr
import Theorems.hex_4a.hex_b7.Thm_GlobalTheory_DatumMove_exists_levOK
import Theorems.hex_92.hex_3d.Thm_GlobalTheory_DatumMove_exists_matrix_inv_mod
import Theorems.hex_db.hex_66.Thm_GlobalTheory_DatumMove_exists_move_const
import Theorems.hex_e3.hex_65.Thm_GlobalTheory_DatumMove_exists_unitary_mod
import Theorems.hex_b6.hex_4b.Thm_GlobalTheory_DatumMove_exists_unitary_of_mod
import Theorems.hex_4a.hex_9b.Thm_GlobalTheory_DatumMove_levMoves_eq
import Theorems.hex_19.hex_61.Thm_GlobalTheory_DatumMove_level_mem_Mfr
import Theorems.hex_cb.hex_4c.Thm_GlobalTheory_DatumMove_phiHat_indPhi
import Theorems.hex_6b.hex_a6.Thm_GlobalTheory_DatumMove_trivAt_act
import Theorems.hex_d4.hex_69.Thm_GlobalTheory_LevelPairing_bar_bar
import Theorems.hex_10.hex_df.Thm_GlobalTheory_LevelPairing_levRep_mk
import Theorems.hex_68.hex_2c.Thm_GlobalTheory_LevelPairing_pairL_congr
import Theorems.hex_bd.hex_bc.Thm_GlobalTheory_LevelPairing_zpow_congr
import Theorems.hex_ab.hex_23.Thm_GlobalTheory_PushKeeps_push_keeps
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Matrix
namespace GlobalTheory.DatumMove
section Arith
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
open GlobalTheory.RepTrivial GlobalTheory.LevelPairing
variable {H : Host E} {Dw : Datum H} {l : Level H}
theorem exists_unitary_moving (c : Coeff l) {bad : ℕ} (hbad : 0 < bad) (x0 x1 : Fin n → LevQc Dw l)
    (h0 : Submodule.span (𝓞 E) (Set.range x0) = ⊤) (h1 : Submodule.span (𝓞 E) (Set.range x1) = ⊤) :
    ∃ γ : Matrix (Fin n) (Fin n) E, IsUnitaryM γ ∧ (actLat γ ⟨stdLat E n⟩).TrivAt bad ∧
      (actLat γ ⟨stdLat E n⟩).TrivAt l.M ∧
      ∀ q q', LevMoves γ q q' → phiHat c (indPhi c x1) q' = phiHat c (indPhi c x0) q := by
  classical
  have hne : Mfr l ≠ ⊥ := by
    intro h
    have h2 := level_mem_Mfr (l := l)
    rw [h, Ideal.mem_bot] at h2
    have h3 := l.three_le
    have h4 : (l.M : ℕ) = 0 := by exact_mod_cast h2
    omega
  have hfin : {P : Ideal (𝓞 E) | P.IsMaximal ∧ Mfr l ≤ P}.Finite := by
    haveI : Finite (𝓞 E ⧸ Mfr l) := by
      first
        | exact Ideal.finiteQuotientOfFreeOfNeBot _ hne
        | infer_instance
    haveI : Finite (Ideal (𝓞 E ⧸ Mfr l)) := Finite.of_injective _ SetLike.coe_injective
    refine Set.Finite.of_finite_image (f := fun P => P.map (Ideal.Quotient.mk (Mfr l))) (Set.toFinite _) ?_
    intro P hP Q hQ hPQ
    have := congrArg (Ideal.comap (Ideal.Quotient.mk (Mfr l))) hPQ
    simp only at this
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_eq_left.2 hP.2, sup_eq_left.2 hQ.2] at this
    exact this
  obtain ⟨g, g', hgg', hg⟩ := exists_matrix_inv_mod (Mfr l) hfin x0 x1 h0 h1
  obtain ⟨B, hB1, hB2⟩ := exists_unitary_mod (H := H) (l := l) g g' hgg'
  obtain ⟨γ, hγ, hbad', hM', hcong⟩ := exists_unitary_of_mod H (by have := l.three_le; omega) hbad B hB1
  refine ⟨γ, hγ, hbad', hM', fun q q' hmv => ?_⟩
  rw [phiHat_indPhi, phiHat_indPhi]
  apply zpow_congr
  have hLq : ∀ z : LevQ Dw l, Submodule.Quotient.mk (levRep z) = z := by
    intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact (Submodule.Quotient.eq _).2 (levRep_mk x)
  have hQc : ∀ z : LevQc Dw l, Submodule.Quotient.mk (qRep z) = z := by
    intro z
    unfold qRep
    first
      | exact Classical.choose_spec (Submodule.Quotient.mk_surjective _ z)
      | exact Classical.choose_spec (Submodule.mkQ_surjective _ z)
      | (generalize_proofs _ hp; simpa using Classical.choose_spec hp)
      | (generalize_proofs _ _ hp; simpa using Classical.choose_spec hp)
  set X1 : Fin n → Dw.La := fun b => qRep (x1 b) with hX1
  set X0 : Fin n → Dw.La := fun b => qRep (x0 b) with hX0
  set Y : Fin n → Dw.La := fun b => levRep (q b) with hY
  set Y' : Fin n → Dw.La := fun b => levRep (q' b) with hY'
  let Y'' : Fin n → Dw.La := fun b => ∑ j, B b j • Y j
  let X2 : Fin n → Dw.La := fun j => ∑ b, H.bar (B b j) • X1 b
  have stepA : (l.M : ℤ) ∣ pairL (l := l) X1 Y' - pairL (l := l) X1 Y'' := by
    apply pairL_congr
    · intro b
      simp
    · intro b
      rw [← Submodule.Quotient.eq]
      show Submodule.Quotient.mk (levRep (q' b)) = Submodule.Quotient.mk (∑ j, B b j • levRep (q j))
      rw [hLq, levMoves_eq hcong hmv b, ← Submodule.mkQ_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Submodule.mkQ_apply, hLq]
  have stepB : pairL (l := l) X1 Y'' = pairL (l := l) X2 Y := by
    simp only [pairL, Y'', X2, Finset.smul_sum, map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Dw.adj, bar_bar, smul_comm (cSep l) (B b j)]
  have stepC : (l.M : ℤ) ∣ pairL (l := l) X2 Y - pairL (l := l) X0 Y := by
    apply pairL_congr
    · intro j
      rw [← Submodule.Quotient.eq]
      show Submodule.Quotient.mk (∑ b, H.bar (B b j) • qRep (x1 b)) = Submodule.Quotient.mk (qRep (x0 j))
      rw [hQc, hg j, ← Submodule.mkQ_apply, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, Submodule.mkQ_apply, hQc, ← sub_eq_zero, ← sub_smul]
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x1 b)
      rw [← hy, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      apply Submodule.smul_mem_smul _ Submodule.mem_top
      have := bar_mem_Mfr (H := H) (l := l) (hB2 b j)
      rwa [map_sub, bar_bar] at this
    · intro b
      simp
  rw [show pairL (l := l) X1 Y' - pairL (l := l) X0 Y =
    (pairL (l := l) X1 Y' - pairL (l := l) X1 Y'') + (pairL (l := l) X2 Y - pairL (l := l) X0 Y) by
      rw [stepB]; ring]
  exact dvd_add stepA stepC
end Arith
end GlobalTheory.DatumMove
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.DatumMove
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)] (nab : NabV Xo c), 1 ≤ Dw.p + Dw.q → l.A = 1 → IsNab Xo c nab → ∀ (bad n : ℕ) (a : (E →+* ℂ) × ℕ → ℕ), 0 < bad → Dom a n → ∀ x0 x1 : Fin n → LevQc Dw l, Submodule.span (𝓞 E) (Set.range x0) = ⊤ → Submodule.span (𝓞 E) (Set.range x1) = ⊤ → {f : Formalism.L2.Pj.Rul Xo c | f ∈ sec Xo c a n ∧ ∃ (La : GenLat E n) (N : ℕ) (P : MvPolynomial (LtN Dw n) c.F), La.Unimod ∧ La.TrivAt bad ∧ La.TrivAt l.M ∧ La.LevOK N l.M ∧ P ∈ harmL c La a ∧ ∀ (p : TRing c.F) (y : FrPt Xo c p.R), thLaValAt Xo c nab (phiHat c (indPhi c x0)) La N P y (f p y)} ⊆ (Submodule.span c.F {f : Formalism.L2.Pj.Rul Xo c | f ∈ sec Xo c a n ∧ ∃ (La : GenLat E n) (N : ℕ) (P : MvPolynomial (LtN Dw n) c.F), La.Unimod ∧ La.TrivAt bad ∧ La.TrivAt l.M ∧ La.LevOK N l.M ∧ P ∈ harmL c La a ∧ ∀ (p : TRing c.F) (y : FrPt Xo c p.R), thLaValAt Xo c nab (phiHat c (indPhi c x1)) La N P y (f p y)} : Set (Formalism.L2.Pj.Rul Xo c)) := by
  intro E _ _ _ H Dw l Xo c _ nab h1 _ hnab bad n a hbad hdom x0 x1 hx0 hx1 f ⟨hf, Λ, N, P, hU, hT, hM, hN, hP, hv⟩
  obtain ⟨γ, hγ, hb, hm, hw⟩ := exists_unitary_moving c (bad := 2 * bad) (by omega) x0 x1 hx0 hx1
  have triv : ∀ d, d ∣ 2 * bad → (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence.actLat γ ⟨stdLat E n⟩).TrivAt d := fun d hd => by
    obtain ⟨k, hk, h⟩ := hb
    exact ⟨k, hk.coprime_dvd_right hd, h⟩
  obtain ⟨N', hN'⟩ := exists_levOK (triv 2 (Dvd.intro _ rfl)) hN
  have hM' := trivAt_act hm hM
  obtain ⟨z, hz⟩ := exists_move_const E H Dw l Xo c nab h1 hnab n hdom.2 Λ γ hU hγ hM hM' _ _ hw N N' hN hN' a P hP.1
  obtain ⟨k1, -, -, k2⟩ := (GlobalTheory.PushKeeps.push_keeps E H Dw l c n a γ hγ).2 Λ
  by_cases hz0 : z = 0
  · have : f = 0 := by
      funext p y
      obtain ⟨v', -, e⟩ := hz p.R y _ (hv p y)
      rw [e, hz0, map_zero, zero_mul]
      rfl
    rw [this]
    exact Submodule.zero_mem _
  · have e : f = z • z⁻¹ • f := by
      funext p y
      change f p y = z • z⁻¹ • f p y
      rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hz0, map_one, one_mul]
    rw [e]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Submodule.smul_mem _ _ hf, _, N', _, k1 hU,
      trivAt_act (triv bad (Dvd.intro_left _ rfl)) hT, hM', hN', k2 P hP, fun p y => ?_⟩)
    obtain ⟨v', hv', e⟩ := hz p.R y _ (hv p y)
    have e2 : (z⁻¹ • f) p y = v' := by
      change z⁻¹ • f p y = v'
      rw [e, Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hz0, map_one, one_mul]
    rw [e2]
    exact hv'
