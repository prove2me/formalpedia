-- Prove2me | Definitions.hex_ec.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IndexZeroForallOfExtend
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IndexZeroForallOfExtend
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T20:12:20.450184+00:00
-- url     : https://prove2.me/theorems/ec74cdb7-e96b-59cd-9cd2-d0cd1ad323cf
-- title:
--   Index Zero Forall Of Extend
-- statement:
--   Definitions and structural lemmas for Index Zero Forall Of Extend, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IndexZeroForallOfExtend.lean

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_ed.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMapStatement
import Definitions.hex_7b.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormRespectsFiltrationStatement
import Definitions.hex_91.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedCohomologyOfFrameStatement
import Definitions.hex_d1.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormRestrictionCocycleStatement
import Definitions.hex_ef.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormCoboundaryRelationStatement
import Theorems.hex_4d.hex_34.Thm_CrystallineSemistableComparison_Auxfc_E1
import Theorems.hex_06.hex_15.Thm_CrystallineSemistableComparison_CechClassBoundaries_cyc
import Theorems.hex_63.hex_65.Thm_CrystallineSemistableComparison_P_ses_cochains
import Theorems.hex_46.hex_a2.Thm_CrystallineSemistableComparison_Pb_Cut_criterion_truncation
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_b5.hex_44.Thm_CrystallineSemistableComparison_Pb_Cut_grConst_1
import Theorems.hex_2a.hex_ba.Thm_CrystallineSemistableComparison_Pb_Cut_isFil_1
import Theorems.hex_f3.hex_16.Thm_GlobalTheory_CatH_DSq_d_d
import Theorems.hex_26.hex_56.Thm_GlobalTheory_CompanionTheory_PolySes_ses
import Theorems.hex_53.hex_71.Thm_GlobalTheory_T_filtration_critical_comparison_map
import Theorems.hex_77.hex_c3.Thm_GlobalTheory_T_frame_form_coboundary_relation
import Theorems.hex_19.hex_b2.Thm_GlobalTheory_T_frame_form_respects_filtration
import Theorems.hex_bb.hex_45.Thm_GlobalTheory_T_frame_form_restriction_cocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
namespace GlobalTheory.CompanionTheory.LocGrInd
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
def fc {Fil : ℤ → IdF Φ.A} (hF : IsFil Φ Fil) {d : ℕ} (E : Frame Φ d) (σ : ∀ T : C, E.D ⟶ T) {j q : ℕ} {r : ℤ}
    (hr : r = j + q) (I : Fin j → Fin d) (x : Φ.A.obj E.D) (hx : x ∈ (Fil q).S E.D) : CH.Cn (gr Fil r) j :=
  fun s => sqMk (Fil r) (Fil (r + 1)) (E.form σ I x s) (by
    subst hr
    have := GlobalTheory.T.frame_form_respects_filtration hF E σ j q I x hx s
    simpa using this)
def fs {Fil : ℤ → IdF Φ.A} (hF : IsFil Φ Fil) {d : ℕ} (E : Frame Φ d) (σ : ∀ T : C, E.D ⟶ T) {j q : ℕ} {r : ℤ}
    (hr : r = j + q) (x : Idx j d → Φ.A.obj E.D) (hx : ∀ I, x I ∈ (Fil q).S E.D) : CH.Cn (gr Fil r) j :=
  ∑ I : Idx j d, fc hF E σ hr I.1 (x I) (hx I)
section Cut
variable {d : ℕ} (Q : Poly Φ) (E : Frame Φ (d + 1)) (σ : ∀ T : C, E.D ⟶ T) (Fil : ℤ → IdF Φ.A)
abbrev Fil1 : ℤ → IdF (Cut.Φ1 E).A := fun r => (Fil r).res (Cut.U E)
example (r : ℤ) : gr (Fil1 E Fil) r = Cut.U E ⋙ gr Fil r := rfl
abbrev G (r : ℤ) : C ⥤ ModuleCat.{0} R := Cut.Pσ Q σ ⋙ Cut.U E ⋙ gr Fil r
def jW (r : ℤ) : gr Fil r ⟶ G Q E σ Fil r := Functor.whiskerRight (Cut.jσ Q σ) (gr Fil r)
theorem ses (hF : IsFil Φ Fil) (r : ℤ) (h0 : Q.Crit Fil (r - 1)) (h1 : Q.Crit Fil r) (h2 : Q.Crit Fil (r + 1)) :
    ∃ β : G Q E σ Fil r ⟶ G Q E σ Fil (r - 1),
      (∀ T, Function.Injective ((jW Q E σ Fil r).app T).hom) ∧
      (∀ T, Function.Exact ((jW Q E σ Fil r).app T).hom (β.app T).hom) ∧
      (∀ T, Function.Surjective (β.app T).hom) ∧
      ∀ (T : C) (c c' : ℕ →₀ Φ.A.obj T) (z : sqM (Fil r) (Fil (r + 1)) (Q.P T)) (z' : sqM (Fil (r - 1)) (Fil (r - 1 + 1)) (Q.P T)),
        (∀ k, c' k = c (k + 1)) →
        z.1 = Ideal.Quotient.mk _ (c.sum fun k y => (Φ.A.map (Q.j T)).hom y * Φ.dp k (Q.X T)) →
        z'.1 = Ideal.Quotient.mk _ (c'.sum fun k y => (Φ.A.map (Q.j T)).hom y * Φ.dp k (Q.X T)) →
        (β.app T).hom z = z' := by
  have cb : ∀ r', Q.Crit Fil (r' + 1) → Q.Crit (fun r => Fil (r + 1)) r' := by
    intro r' h T b
    refine (h T b).trans (forall_congr' fun k => ?_)
    have e : r' + 1 - (k : ℤ) = r' - k + 1 := by ring
    rw [e]
  obtain ⟨β, i, e, s, f⟩ := GlobalTheory.T.filtration_critical_comparison_map Q E Fil (fun r => Fil (r + 1)) r (fun r' T => hF.anti (by omega) T) h1 h0 (cb _ h2) (cb _ (by simpa using h1))
  exact ⟨Functor.whiskerLeft (Pt.Sσ σ) β, fun T => i _, fun T => e _, fun T => s _, fun T c c' z z' h h' h'' => f ((Pt.Sσ σ).obj T) c c' z z' h h' h''⟩
abbrev Jm (r : ℤ) : CH.Mor (gr Fil r) (G Q E σ Fil r) (RingHom.id R) := CH.Mor.ofNatTrans (jW Q E σ Fil r)
abbrev Pm (r : ℤ) : CH.Mor (Cut.U E ⋙ gr Fil r) (G Q E σ Fil r) (RingHom.id R) := CH.Mor.restrict (Cut.U E ⋙ gr Fil r) (Cut.Pσ Q σ)
variable {Fil}
def cfs (hF : IsFil Φ Fil) {j q : ℕ} {r : ℤ} (hr : r = j + q) (x : Idx j d → Φ.A.obj E.D) (hx : ∀ I, x I ∈ (Fil q).S E.D) :
    CH.Cn (Cut.U E ⋙ gr Fil r) j :=
  fs (Cut.isFil_1 hF) (Cut.E1 E) Cut.can hr x hx
def fsS (hF : IsFil Φ Fil) {j q : ℕ} {r : ℤ} (hr : r = j + q) (x : Idx j d → Φ.A.obj E.D) (hx : ∀ I, x I ∈ (Fil q).S E.D) :
    CH.Cn (gr Fil r) j :=
  ∑ I : Idx j d, fc hF E σ hr (Fin.succ ∘ I.1) (x I) (hx I)
def fsZ (hF : IsFil Φ Fil) {j q : ℕ} {r : ℤ} (hr : r = (j + 1 : ℕ) + q) (x : Idx j d → Φ.A.obj E.D) (hx : ∀ I, x I ∈ (Fil q).S E.D) :
    CH.Cn (gr Fil r) (j + 1) :=
  ∑ I : Idx j d, fc hF E σ hr (Fin.cons 0 (Fin.succ ∘ I.1)) (x I) (hx I)
theorem mem_y (hF : IsFil Φ Fil) {j q : ℕ} {r : ℤ} (hr : r = (j + 1 : ℕ) + q) (I : Fin j → Fin (d + 1)) (x : Φ.A.obj E.D)
    (hx : x ∈ (Fil q).S E.D) (s : ComposableArrows C j) :
    (Q.X (s.obj (Fin.last j)) + (Φ.A.map (Q.j _)).hom (E.a σ 0 (s.map (homOfLE (Fin.zero_le (Fin.last j)))))) *
      (Φ.A.map (Q.j _)).hom (E.form σ I x s) ∈ (Fil r).S (Q.P (s.obj (Fin.last j))) := by
  have h1 : Q.X (s.obj (Fin.last j)) + (Φ.A.map (Q.j _)).hom (E.a σ 0 (s.map (homOfLE (Fin.zero_le (Fin.last j))))) ∈
      (Fil ((1 : ℕ) : ℤ)).S (Q.P (s.obj (Fin.last j))) := by
    have : (Fil ((1 : ℕ) : ℤ)).S (Q.P (s.obj (Fin.last j))) = Φ.J.S _ := by simpa using hF.one _
    rw [this]
    exact Ideal.add_mem _ (Q.X_mem _) (Φ.J.map_mem _ (E.mem 0 _ _))
  have h2 := (Fil _).map_mem (Q.j (s.obj (Fin.last j))) (GlobalTheory.T.frame_form_respects_filtration hF E σ j q I x hx s)
  have h3 := hF.mul 1 (j + q) _ h1 h2
  have e : (((1 + (j + q) : ℕ)) : ℤ) = r := by subst hr; push_cast; ring
  rwa [e] at h3
def yc (hF : IsFil Φ Fil) {j q : ℕ} {r : ℤ} (hr : r = (j + 1 : ℕ) + q) (I : Fin j → Fin (d + 1)) (x : Φ.A.obj E.D)
    (hx : x ∈ (Fil q).S E.D) : CH.Cn (G Q E σ Fil r) j :=
  fun s => sqMk (Fil r) (Fil (r + 1)) _ (mem_y Q E σ hF hr I x hx s)
theorem d_yc (hF : IsFil Φ Fil) (hc : E.GrConst Fil) {j q : ℕ} {r : ℤ} (hr : r = (j + 1 : ℕ) + q) (I : Fin j → Fin d) (x : Φ.A.obj E.D)
    (hx : x ∈ (Fil q).S E.D) :
    CH.d _ j (yc Q E σ hF hr (Fin.succ ∘ I) x hx) =
      -(Jm Q E σ Fil r).pullC (j + 1) (fc hF E σ hr (Fin.cons 0 (Fin.succ ∘ I)) x hx) :=
  GlobalTheory.T.frame_form_coboundary_relation Q hF E σ hc j q r (by rw [hr]; push_cast; ring) I x hx _ _ (fun s => rfl) (fun s => rfl)
theorem pull_fc (hF : IsFil Φ Fil) (hc : E.GrConst Fil) {j q : ℕ} {r : ℤ} (hr : r = j + q) (I : Fin j → Fin d) (x : Φ.A.obj E.D)
    (hx : x ∈ (Fil q).S E.D) :
    (Pm Q E σ Fil r).pullC j (fc (Cut.isFil_1 hF) (Cut.E1 E) Cut.can hr I x hx) =
      (Jm Q E σ Fil r).pullC j (fc hF E σ hr (Fin.succ ∘ I) x hx) :=
  GlobalTheory.T.frame_form_restriction_cocycle Q hF E σ hc j q r hr I x hx _ _ (fun s => rfl) (fun s => rfl)
end Cut
section Idx
variable {j d : ℕ}
def idxS (I : Idx j d) : Idx j (d + 1) := ⟨Fin.succ ∘ I.1, (Fin.strictMono_succ).comp I.2⟩
theorem cons_mono (I : Idx j d) : StrictMono (Fin.cons 0 (Fin.succ ∘ I.1) : Fin (j + 1) → Fin (d + 1)) := by
  intro a b hab
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => exact absurd hab (lt_irrefl _)
    | succ b => simpa using Fin.succ_pos _
  | succ a =>
    induction b using Fin.cases with
    | zero => exact absurd hab (Fin.not_lt_zero _)
    | succ b => simpa using I.2 (Fin.succ_lt_succ_iff.1 hab)
def idxZ (I : Idx j d) : Idx (j + 1) (d + 1) := ⟨Fin.cons 0 (Fin.succ ∘ I.1), cons_mono I⟩
theorem idx_bij : Function.Bijective (Sum.elim idxS idxZ : Idx (j + 1) d ⊕ Idx j d → Idx (j + 1) (d + 1)) := by
  constructor
  · rintro (a | a) (b | b) h
    · refine congrArg Sum.inl (Subtype.ext (funext fun k => Fin.succ_injective _ (congrFun (congrArg Subtype.val h) k)))
    · have := congrFun (congrArg Subtype.val h) 0
      simp [idxS, idxZ] at this
    · have := congrFun (congrArg Subtype.val h) 0
      simp [idxS, idxZ] at this
      exact absurd this.symm (Fin.succ_ne_zero _)
    · refine congrArg Sum.inr (Subtype.ext (funext fun k => Fin.succ_injective _ ?_))
      simpa [idxZ] using congrFun (congrArg Subtype.val h) k.succ
  · intro I
    by_cases h : I.1 0 = 0
    · have ne : ∀ k : Fin j, I.1 k.succ ≠ 0 := fun k e => by
        have := I.2 (Fin.succ_pos k)
        rw [h, e] at this
        exact lt_irrefl _ this
      refine ⟨Sum.inr ⟨fun k => (I.1 k.succ).pred (ne k), fun a b hab => ?_⟩, Subtype.ext (funext fun k => ?_)⟩
      · exact Fin.pred_lt_pred_iff.2 (I.2 (Fin.succ_lt_succ_iff.2 hab))
      · induction k using Fin.cases with
        | zero => simpa [idxZ] using h.symm
        | succ k => simp [idxZ]
    · have ne : ∀ k : Fin (j + 1), I.1 k ≠ 0 := fun k e => by
        have := I.2.monotone (Fin.zero_le k)
        rw [e] at this
        exact h (Fin.le_zero_iff.1 this)
      refine ⟨Sum.inl ⟨fun k => (I.1 k).pred (ne k), fun a b hab => ?_⟩, Subtype.ext (funext fun k => ?_)⟩
      · exact Fin.pred_lt_pred_iff.2 (I.2 hab)
      · simp [idxS]
theorem index_zero_extend_bij : Function.Bijective (idxS : Idx 0 d → Idx 0 (d + 1)) :=
  ⟨fun a b _ => Subtype.ext (funext fun k => k.elim0),
    fun b => ⟨⟨fun k => k.elim0, fun a => a.elim0⟩, Subtype.ext (funext fun k => k.elim0)⟩⟩
end Idx
theorem cyc0 {Fil : ℤ → IdF Φ.A} (hF : IsFil Φ Fil) (E : Frame Φ 0) (σ : ∀ T : C, E.D ⟶ T) {j q : ℕ} {r : ℤ} (hr : r = j + q)
    (I : Idx j 0) (x : Φ.A.obj E.D) (hx : x ∈ (Fil q).S E.D) : CH.d (gr Fil r) j (fc hF E σ hr I.1 x hx) = 0 := by
  obtain rfl : j = 0 := by
    by_contra h
    exact (I.1 ⟨0, by omega⟩).elim0
  funext s
  have v : ∀ i : Fin 2, (Φ.A.map (GlobalTheory.CatH.toLast i s)).hom (E.form σ I.1 x (GlobalTheory.CatH.face i s)) =
      (Φ.A.map (σ (s.obj (Fin.last 1)))).hom x := by
    intro i
    simp only [Frame.form, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    rw [← Cut.mapA_comp, E.ext' (σ := _ ≫ GlobalTheory.CatH.toLast i s) (σ' := σ (s.obj (Fin.last 1))) (fun i => i.elim0)]
  have t : ((gr Fil r).map (GlobalTheory.CatH.toLast 0 s)).hom (fc hF E σ hr I.1 x hx (GlobalTheory.CatH.face 0 s)) =
      ((gr Fil r).map (GlobalTheory.CatH.toLast 1 s)).hom (fc hF E σ hr I.1 x hx (GlobalTheory.CatH.face 1 s)) :=
    Subtype.ext (show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ from congrArg _ ((v 0).trans (v 1).symm))
  change ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • ((gr Fil r).map (GlobalTheory.CatH.toLast i s)).hom (fc hF E σ hr I.1 x hx (GlobalTheory.CatH.face i s)) = 0
  rw [Fin.sum_univ_two]
  change (-1 : ℤ) ^ 0 • _ + (-1 : ℤ) ^ 1 • _ = (0 : _)
  rw [t]
  simp
theorem cyc : ∀ (d : ℕ) {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} (Q : Poly Φ) {Fil : ℤ → IdF Φ.A}
    (hF : IsFil Φ Fil) (E : Frame Φ d) (σ : ∀ T : C, E.D ⟶ T) (hc : E.GrConst Fil) (r : ℤ)
    (hQ : ∀ r' ≤ r + 1, Q.Crit Fil r') {j q : ℕ} (hr : r = j + q) (I : Idx j d) (x : Φ.A.obj E.D) (hx : x ∈ (Fil q).S E.D),
    CH.d (gr Fil r) j (fc hF E σ hr I.1 x hx) = 0 := by
  intro d
  induction d with
  | zero =>
    intro R _ C _ Φ Q Fil hF E σ hc r hQ j q hr I x hx
    exact cyc0 hF E σ hr I x hx
  | succ d ih =>
    intro R _ C _ Φ Q Fil hF E σ hc r hQ j q hr I x hx
    obtain ⟨β, bi, be, bs, bf⟩ := ses Q E σ Fil hF r (hQ _ (by omega)) (hQ _ (by omega)) (hQ _ (by omega))
    obtain ⟨c1, -, -⟩ := CrystallineSemistableComparison.P.ses_cochains (jW Q E σ Fil r) β bi be bs
    have caseS : ∀ {j q : ℕ} (hr : r = j + q) (I : Idx j d) (x : Φ.A.obj E.D) (hx : x ∈ (Fil q).S E.D),
        CH.d (gr Fil r) j (fc hF E σ hr (idxS I).1 x hx) = 0 := by
      intro j q hr I x hx
      have h := ih (Cut.Q1 Q) (Cut.isFil_1 hF) (Cut.E1 E) Cut.can (Cut.grConst_1 hc) r
        (fun r' h => Cut.criterion_truncation Q (hQ r' h)) hr I x hx
      apply c1 (j + 1)
      rw [map_zero]
      change (Jm Q E σ Fil r).pullC (j + 1) (CH.d _ j _) = 0
      rw [← CH.Mor.d_pullC]
      refine (congrArg (CH.d _ j) (pull_fc Q E σ hF hc hr I.1 x hx).symm).trans ?_
      rw [CH.Mor.d_pullC]
      exact (congrArg ((Pm Q E σ Fil r).pullC (j + 1)) h).trans (map_zero _)
    have caseZ : ∀ {j q : ℕ} (hr : r = (j + 1 : ℕ) + q) (I : Idx j d) (x : Φ.A.obj E.D) (hx : x ∈ (Fil q).S E.D),
        CH.d (gr Fil r) (j + 1) (fc hF E σ hr (idxZ I).1 x hx) = 0 := by
      intro j q hr I x hx
      apply c1 (j + 2)
      rw [map_zero]
      change (Jm Q E σ Fil r).pullC (j + 2) (CH.d _ (j + 1) _) = 0
      rw [← CH.Mor.d_pullC]
      have e : (Jm Q E σ Fil r).pullC (j + 1) (fc hF E σ hr (idxZ I).1 x hx) = -CH.d _ j (yc Q E σ hF hr (Fin.succ ∘ I.1) x hx) := by
        rw [d_yc Q E σ hF hc hr I.1 x hx, neg_neg]
        rfl
      rw [e, map_neg, CH.d_d, neg_zero]
    cases j with
    | zero =>
      obtain ⟨I', rfl⟩ := index_zero_extend_bij.2 I
      exact caseS hr I' x hx
    | succ n =>
      obtain ⟨z, rfl⟩ := idx_bij.2 I
      rcases z with I' | I'
      · exact caseS hr I' x hx
      · exact caseZ hr I' x hx
theorem d_fs {d : ℕ} (Q : Poly Φ) {Fil : ℤ → IdF Φ.A} (hF : IsFil Φ Fil) (E : Frame Φ d) (σ : ∀ T : C, E.D ⟶ T)
    (hc : E.GrConst Fil) (r : ℤ) (hQ : ∀ r' ≤ r + 1, Q.Crit Fil r') {j q : ℕ} (hr : r = j + q) (x : Idx j d → Φ.A.obj E.D)
    (hx : ∀ I, x I ∈ (Fil q).S E.D) : CH.d (gr Fil r) j (fs hF E σ hr x hx) = 0 := by
  unfold fs
  rw [map_sum]
  exact Finset.sum_eq_zero fun I _ => cyc d Q hF E σ hc r hQ hr I _ _
section Cut2
variable {d : ℕ} (Q : Poly Φ) (E : Frame Φ (d + 1)) (σ : ∀ T : C, E.D ⟶ T) {Fil : ℤ → IdF Φ.A}
theorem d_cfs (hF : IsFil Φ Fil) (hc : E.GrConst Fil) (r : ℤ) (hQ : ∀ r' ≤ r + 1, Q.Crit Fil r') {j q : ℕ} (hr : r = j + q)
    (x : Idx j d → Φ.A.obj E.D) (hx : ∀ I, x I ∈ (Fil q).S E.D) : CH.d _ j (cfs E hF hr x hx) = 0 :=
  d_fs (Cut.Q1 Q) (Cut.isFil_1 hF) (Cut.E1 E) Cut.can (Cut.grConst_1 hc) r (fun r' h => Cut.criterion_truncation Q (hQ r' h)) hr x hx
theorem d_fsS (hF : IsFil Φ Fil) (hc : E.GrConst Fil) (r : ℤ) (hQ : ∀ r' ≤ r + 1, Q.Crit Fil r') {j q : ℕ} (hr : r = j + q)
    (x : Idx j d → Φ.A.obj E.D) (hx : ∀ I, x I ∈ (Fil q).S E.D) : CH.d _ j (fsS E σ hF hr x hx) = 0 := by
  unfold fsS
  rw [map_sum]
  exact Finset.sum_eq_zero fun I _ => cyc (d + 1) Q hF E σ hc r hQ hr (idxS I) _ _
def ys (hF : IsFil Φ Fil) {j q : ℕ} {r : ℤ} (hr : r = (j + 1 : ℕ) + q) (x : Idx j d → Φ.A.obj E.D)
    (hx : ∀ I, x I ∈ (Fil q).S E.D) : CH.Cn (G Q E σ Fil r) j :=
  ∑ I : Idx j d, yc Q E σ hF hr (Fin.succ ∘ I.1) (x I) (hx I)
def St (d : ℕ) : Prop :=
  ∀ {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} (Q : Poly Φ) {Fil : ℤ → IdF Φ.A}
    (hF : IsFil Φ Fil) (E : Frame Φ d) (σ : ∀ T : C, E.D ⟶ T) (hc : E.GrConst Fil) (r : ℤ)
    (hQ : ∀ r' ≤ r + 1, Q.Crit Fil r') (j : ℕ),
    (r < j → Subsingleton (CH.H (gr Fil r) j)) ∧
    ∀ q : ℕ, r = j + q →
      (∀ c : CH.H (gr Fil r) j, ∃ x : Idx j d → Φ.A.obj E.D, (∀ I, x I ∈ (Fil q).S E.D) ∧
        Rep (Fil r) (Fil (r + 1)) (fun s => ∑ I : Idx j d, E.form σ I.1 (x I) s) c) ∧
      ∀ x : Idx j d → Φ.A.obj E.D, (∀ I, x I ∈ (Fil q).S E.D) →
        Rep (Fil r) (Fil (r + 1)) (fun s => ∑ I : Idx j d, E.form σ I.1 (x I) s) 0 → ∀ I, x I ∈ (Fil ((q : ℤ) + 1)).S E.D
end Cut2
section Glue
variable {j d : ℕ} {α : Type*}
end Glue
end GlobalTheory.CompanionTheory.LocGrInd


