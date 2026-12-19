-- Prove2me | solution 1 for RobustTechReg.lemma_7_v2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:44:54.458872+00:00
-- url     : https://prove2.me/submissions/0126a03a-4f1f-41db-a463-af9468826f63

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open RobustTechReg

noncomputable section

open Set
open scoped ProbabilityTheory

/-- Detect a measurable event in a hidden time coordinate, retaining every almost sure constraint on its witnesses. -/
private lemma detect {X Y Z : Type*} [MeasurableSpace X] [mY : MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    (P : Measure X) [IsFiniteMeasure P] (f : X → Y) (hf : Measurable f)
    (τ : X → Z) (hτ : Measurable τ) (D : Set (Y × Z)) (hD : MeasurableSet D) :
    ∃ B : Set Y, MeasurableSet B ∧ (∀ᵐ x ∂P, (f x,τ x) ∈ D → f x ∈ B) ∧
      ∀ V : Set (Y × Z), MeasurableSet V → (∀ᵐ x ∂P, (f x,τ x) ∈ D → (f x,τ x) ∈ V) →
        ∀ᵐ x ∂P, f x ∈ B → ∃ z, (f x,z) ∈ D ∧ (f x,z) ∈ V := by
  let K := condDistrib τ f P
  let B := {y | 0 < K y (Prod.mk y ⁻¹' D)}
  have hm : MeasurableSet B := measurableSet_lt measurable_const
    (Kernel.measurable_kernel_prodMk_left hD)
  have hm' := hf.prodMk hτ
  haveI : IsFiniteMeasure (P.map f) := Measure.isFiniteMeasure_map _ _
  have e : P.map f ⊗ₘ K = P.map (fun x => (f x, τ x)) := compProd_map_condDistrib hτ.aemeasurable
  refine ⟨B,hm,?_,?_⟩
  · let U := D ∩ Prod.fst ⁻¹' Bᶜ
    have hu : MeasurableSet U := hD.inter (measurable_fst hm.compl)
    have hz : (P.map (fun x => (f x,τ x))) U = 0 := by
      rw [← e, Measure.compProd_apply hu]
      refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hu)).mpr ?_
      refine Eventually.of_forall fun y => ?_
      by_cases h : y ∈ B
      · have he : Prod.mk y ⁻¹' U = ∅ := by ext; simp [U,h]
        change K y (Prod.mk y ⁻¹' U) = 0
        rw [he, measure_empty]
      · exact measure_mono_null (preimage_mono inter_subset_left) (nonpos_iff_eq_zero.mp (not_lt.mp h))
    rw [Measure.map_apply hm' hu] at hz
    rw [ae_iff]
    exact measure_mono_null (fun x hx => by simpa [U, _root_.not_imp] using hx) hz
  · intro V hV h
    have ha : ∀ᵐ p ∂P.map f ⊗ₘ K, p ∈ D → p ∈ V := by
      rw [e]
      have he : MeasurableSet {p | p ∈ D → p ∈ V} := by
        simp only [imp_iff_not_or]
        exact hD.compl.union hV
      exact (ae_map_iff hm'.aemeasurable he).mpr h
    have h' := ae_of_ae_map hf.aemeasurable (Measure.ae_ae_of_ae_compProd ha)
    filter_upwards [h'] with x hx hb
    by_contra hn
    apply (show 0 < K (f x) _ from hb).ne'
    rw [ae_iff] at hx
    refine measure_mono_null (fun z hz => ?_) hx
    exact fun h => hn ⟨z,hz,h hz⟩

variable {Ω : Type*} [MeasurableSpace Ω] {L : TechSpace} {M : Model Ω}

private def last (L : TechSpace) : L.Lvl := ⟨L.top,L.isCompact.sSup_mem L.nonempty⟩
private lemma leLast (x : L.Lvl) : x ≤ last L := le_csSup L.isCompact.bddAbove x.property

private lemma thresholdTime (L : TechSpace) (q : ℚ) :
    ∃ t : L.Lvl, ∀ x : L.Lvl, (x : ℝ) ≤ q → x ≤ t ∧ (t : ℝ) ≤ q := by
  by_cases hn : (L.carrier ∩ Iic (q : ℝ)).Nonempty
  · obtain ⟨t,ht,h⟩ := (L.isCompact.inter_right isClosed_Iic).exists_isGreatest hn
    exact ⟨⟨t,ht.1⟩, fun x hx => ⟨h ⟨x.property,hx⟩,ht.2⟩⟩
  · exact ⟨L.bot, fun x hx => (hn ⟨x,x.property,hx⟩).elim⟩

private lemma stopReal (G : Filtration L.Lvl ‹MeasurableSpace Ω›) {l : Ω → L.Lvl}
    (hl : IsStopLevel G l) (t : L.Lvl) :
    Measurable[G t] (fun ω => ((min (l ω) t : L.Lvl) : ℝ)) := by
  apply measurable_of_Iic
  intro r
  by_cases h : (t : ℝ) ≤ r
  · have e : (fun ω => ((min (l ω) t : L.Lvl) : ℝ)) ⁻¹' Iic r = Set.univ := by
      ext ω
      exact iff_true_intro (le_trans (show ((min (l ω) t : L.Lvl) : ℝ) ≤ t from min_le_right _ _) h)
    rw [e]; exact MeasurableSet.univ
  by_cases hn : (L.carrier ∩ Iic r).Nonempty
  · obtain ⟨x,hx,hmax⟩ := (L.isCompact.inter_right isClosed_Iic).exists_isGreatest hn
    let y : L.Lvl := ⟨x,hx.1⟩
    have hy : y ≤ t := show x ≤ (t : ℝ) from le_trans (show x ≤ r from hx.2) (le_of_not_ge h)
    have e : (fun ω => ((min (l ω) t : L.Lvl) : ℝ)) ⁻¹' Iic r = {ω | l ω ≤ y} := by
      ext ω
      change min (l ω : ℝ) (t : ℝ) ≤ r ↔ (l ω : ℝ) ≤ x
      rw [min_le_iff, or_iff_left h]
      exact ⟨fun hw => hmax ⟨(l ω).property,hw⟩, fun hw => hw.trans hx.2⟩
    rw [e]
    apply G.mono hy
    simpa using IsStoppingTime.measurableSet_le hl y
  · have e : (fun ω => ((min (l ω) t : L.Lvl) : ℝ)) ⁻¹' Iic r = ∅ := by
      ext ω
      exact iff_false_intro fun hw => hn ⟨_, (min (l ω) t).property, hw⟩
    rw [e]; simp

private lemma stopMeas (G : Filtration L.Lvl ‹MeasurableSpace Ω›) {l : Ω → L.Lvl}
    (hl : IsStopLevel G l) : Measurable l := by
  have h := (stopReal G hl (last L)).mono (G.le _) le_rfl
  simp only [min_eq_left (leLast _)] at h
  exact h.subtype_mk

private lemma debut (S : Setting M L) (u : ℚ → L.Lvl) (B : ℚ → Set Ω)
    (hm : ∀ i, MeasurableSet[S.G (u i)] (B i)) :
    ∃ s, IsStopLevel S.G s ∧ (∀ ω i, ω ∈ B i → s ω ≤ u i) ∧
      ∀ ω, s ω < last L → ∀ ε : ℝ, 0 < ε → ∃ i, ω ∈ B i ∧ (u i : ℝ) < (s ω : ℝ) + ε := by
  haveI : CompactSpace L.Lvl := isCompact_iff_compactSpace.mp L.isCompact
  let A := fun ω => {x | x = last L ∨ ∃ i, ω ∈ B i ∧ u i = x}
  have hn (ω) : (closure (A ω)).Nonempty := ⟨last L, subset_closure (Or.inl rfl)⟩
  choose s hs using fun ω => isClosed_closure.isCompact.exists_isLeast (hn ω)
  have hsu (ω i) (h : ω ∈ B i) : s ω ≤ u i := (hs ω).2 (subset_closure (Or.inr ⟨i,h,rfl⟩))
  have near (ω) (r : ℝ) (h : (s ω : ℝ) < r) : ∃ x ∈ A ω, (x : ℝ) < r := by
    by_contra! hnot
    have hcl : closure (A ω) ⊆ (fun x : L.Lvl => (x : ℝ)) ⁻¹' Ici r :=
      closure_minimal (fun x hx => hnot x hx) (isClosed_Ici.preimage continuous_subtype_val)
    exact h.not_ge (hcl (hs ω).1)
  refine ⟨s, ?_, hsu, ?_⟩
  · intro t
    simp only [WithTop.coe_le_coe]
    apply S.G_rc t
    rw [MeasurableSpace.measurableSet_iInf]
    intro ε
    rw [MeasurableSpace.measurableSet_iInf]
    intro he
    have hle (x : L.Lvl) (h : (x : ℝ) < (t : ℝ) + ε) :
        S.G x ≤ ⨆ y : L.Lvl, ⨆ (_ : t ≤ y ∧ (y : ℝ) < (t : ℝ) + ε), S.G y := by
      rcases le_total x t with ht|ht
      · exact le_iSup₂_of_le t ⟨le_rfl, lt_add_of_pos_right _ he⟩ (S.G.mono ht)
      · exact le_iSup₂_of_le x ⟨ht,h⟩ le_rfl
    let I := {q : ℚ | (t : ℝ) < q ∧ (q : ℝ) < (t : ℝ) + ε}
    have eq : {ω | s ω ≤ t} = ⋂ q ∈ I, {ω | (s ω : ℝ) < q} := by
      ext ω
      rw [mem_iInter₂]
      constructor
      · exact fun h q hq => lt_of_le_of_lt (show (s ω : ℝ) ≤ t from h) hq.1
      · intro h
        change (s ω : ℝ) ≤ t
        by_contra! ha
        obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min ha (lt_add_of_pos_right _ he))
        exact (lt_min_iff.mp hq').1.not_ge (le_of_lt (h q ⟨hq,(lt_min_iff.mp hq').2⟩))
    rw [eq]
    refine MeasurableSet.biInter (Set.to_countable _) fun q hq => ?_
    by_cases htop : ((last L : L.Lvl) : ℝ) < q
    · have hu : {ω | (s ω : ℝ) < q} = Set.univ := by
        ext ω
        exact iff_true_intro (lt_of_le_of_lt (show (s ω : ℝ) ≤ last L from leLast _) htop)
      rw [hu]; exact MeasurableSet.univ
    · have hu : {ω | (s ω : ℝ) < q} = ⋃ i ∈ {i | (u i : ℝ) < q}, B i := by
        ext ω
        rw [mem_iUnion₂]
        constructor
        · intro hw
          obtain ⟨x,hx,hx'⟩ := near ω q hw
          rcases hx with rfl | ⟨i,hb,rfl⟩
          · exact (htop hx').elim
          · exact ⟨i,hx',hb⟩
        · rintro ⟨i,hi,hb⟩
          exact lt_of_le_of_lt (show (s ω : ℝ) ≤ u i from hsu ω i hb) hi
      rw [hu]
      exact MeasurableSet.biUnion (Set.to_countable _) fun i hi =>
        hle _ (lt_trans hi hq.2) _ (hm i)
  · intro ω ht ε hε
    have hl : (s ω : ℝ) < last L := ht
    obtain ⟨x,hx,hx'⟩ := near ω _ (lt_min hl (lt_add_of_pos_right _ hε))
    rcases hx with rfl|⟨i,hb,rfl⟩
    · exact (lt_irrefl _ (lt_min_iff.mp hx').1).elim
    · exact ⟨i,hb,(lt_min_iff.mp hx').2⟩

private lemma progressiveCut {X : Type*} [MeasurableSpace X] (t : L.Lvl) (a : ℝ) (q : EReal)
    (φ : L.Lvl → X → EReal)
    (hm : Measurable (fun p : Iic t × X => φ p.1 p.2)) :
    MeasurableSet {p : X × L.Lvl | p.2 ≤ t ∧ a ≤ (p.2 : ℝ) ∧ φ p.2 p.1 ≤ q} := by
  have hx : Measurable (fun p : X × L.Lvl => (⟨min p.2 t, mem_Iic.mpr (min_le_right _ _)⟩ : Iic t)) :=
    (measurable_snd.min measurable_const).subtype_mk
  have he : {p : X × L.Lvl | p.2 ≤ t ∧ a ≤ (p.2 : ℝ) ∧ φ p.2 p.1 ≤ q} =
      {p : X × L.Lvl | p.2 ≤ t} ∩ {p | a ≤ (p.2 : ℝ)} ∩ {p | φ (min p.2 t) p.1 ≤ q} := by
    ext p
    by_cases h : p.2 ≤ t <;> simp [h,min_eq_left]
  rw [he]
  exact ((measurableSet_le measurable_snd measurable_const).inter
    (measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_snd))).inter
    (measurableSet_le (hm.comp (hx.prodMk measurable_fst)) measurable_const)

private lemma sectionHit (S : Setting M L) (φ : L.Lvl → Ω → EReal) (hφ : InPhi_v2 S φ)
    (τ : Ω → L.Lvl) (hτ : Measurable τ) (a : ℝ) (q : EReal) :
    ∃ s, IsStopLevel S.G s ∧ ∀ᵐ ω ∂M.P, a ≤ (τ ω : ℝ) → φ (τ ω) ω ≤ q →
      s ω ≤ τ ω ∧ a ≤ (s ω : ℝ) ∧ φ (s ω) ω ≤ q := by
  have : IsProbabilityMeasure M.P := M.isProb
  have : StandardBorelSpace L.Lvl := L.isCompact.isClosed.measurableSet.standardBorel
  choose u hu using thresholdTime L
  let D := fun i : ℚ => {p : Ω × L.Lvl | p.2 ≤ u i ∧ a ≤ (p.2 : ℝ) ∧ φ p.2 p.1 ≤ q}
  have hm (i) : MeasurableSet[(S.G (u i)).prod inferInstance] (D i) :=
    @progressiveCut L Ω (S.G (u i)) (u i) a q φ (hφ.2.1 (u i)).measurable
  choose B hb hcover hwnd using fun i => detect (mY := S.G (u i)) M.P id
    (measurable_id.mono le_rfl (S.G.le _)) τ hτ (D i) (hm i)
  obtain ⟨s,hs,hsu,hnear⟩ := debut S u B hb
  have hle : ∀ᵐ ω ∂M.P, a ≤ (τ ω : ℝ) → φ (τ ω) ω ≤ q → s ω ≤ τ ω := by
    filter_upwards [ae_all_iff.mpr hcover] with ω hw
    intro ha hq
    change (s ω : ℝ) ≤ (τ ω : ℝ)
    by_contra! he
    obtain ⟨i,h₁,h₂⟩ := exists_rat_btwn he
    obtain ⟨h₃,h₄⟩ := hu i (τ ω) h₁.le
    exact h₂.not_ge (le_trans (show (s ω : ℝ) ≤ u i from hsu _ _ (hw i ⟨h₃,ha,hq⟩)) h₄)
  have hh (i : ℚ) : ∀ᵐ ω ∂M.P, ω ∈ B i →
      ∃ x : L.Lvl, (x ≤ u i ∧ a ≤ (x : ℝ) ∧ φ x ω ≤ q) ∧ min (s ω) (u i) ≤ x := by
    let V := {p : Ω × L.Lvl | min (s p.1) (u i) ≤ p.2}
    have hv : MeasurableSet[(S.G (u i)).prod inferInstance] V := by
      have hm' : Measurable[S.G (u i)] (fun ω => min (s ω) (u i)) := (stopReal S.G hs (u i)).subtype_mk
      exact measurableSet_le (hm'.comp measurable_fst) measurable_snd
    apply hwnd i V hv
    filter_upwards [hle] with ω hw
    exact fun h => (min_le_left _ _).trans (hw h.2.1 h.2.2)
  refine ⟨s,hs,?_⟩
  filter_upwards [hle, ae_all_iff.mpr hh] with ω hw ha
  intro h₁ h₂
  have h := hw h₁ h₂
  refine ⟨h, ?_⟩
  rcases (leLast (s ω)).eq_or_lt with he|ht
  · rw [le_antisymm h ((leLast _).trans he.ge)]; exact ⟨h₁,h₂⟩
  let A := {x : L.Lvl | a ≤ (x : ℝ) ∧ φ x ω ≤ q}
  have hc : IsClosed A := (isClosed_Ici.preimage continuous_subtype_val).inter
    ((hφ.1.2.1 ω).isClosed_preimage q)
  change s ω ∈ A
  rw [← hc.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨i,hi,hi'⟩ := hnear ω ht ε hε
  obtain ⟨x,⟨hx,hx'⟩,hle⟩ := ha i hi
  rw [min_eq_left (hsu _ _ hi)] at hle
  refine ⟨x,hx',?_⟩
  change dist (s ω : ℝ) (x : ℝ) < ε
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (show (s ω : ℝ) ≤ x from hle))]
  linarith [show (x : ℝ) ≤ u i from hx]

private lemma transfers (S : Setting M L) (φ : L.Lvl → Ω → EReal) (hφ : InPhi_v2 S φ)
    (b : Ω → L.Lvl) (hb : IsStopLevel S.G b) (hopt : IsLimitWithOption S φ b)
    (τ : Ω → L.Lvl) (hτ : Measurable τ) :
    ∀ᵐ ω ∂M.P, (b ω < τ ω → φ (τ ω) ω = ⊤) ∧
      (τ ω ≤ b ω → φ (b ω) ω ≤ φ (τ ω) ω) := by
  choose s hs hhit using fun a q : ℚ => sectionHit S φ hφ τ hτ a ((q : ℝ) : EReal)
  have hlim (a q : ℚ) := hopt.1 _ (hs a q)
  have hsub (q : ℚ) : IsStopLevel S.G (fun ω => min (s 0 q ω) (b ω)) := by
    simpa [IsStopLevel] using IsStoppingTime.min (hs 0 q) hb
  have hc (q : ℚ) := hopt.2 _ (hsub q) (Eventually.of_forall fun _ => min_le_right _ _)
  filter_upwards [ae_all_iff.mpr (fun a => ae_all_iff.mpr (hhit a)),
    ae_all_iff.mpr (fun a => ae_all_iff.mpr (hlim a)), ae_all_iff.mpr hc] with ω hw hl hc'
  constructor
  · intro h
    by_contra hne
    obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (show (b ω : ℝ) < τ ω from h)
    obtain ⟨q,hq,hq'⟩ := EReal.lt_iff_exists_rat_btwn.mp (lt_top_iff_ne_top.mpr hne)
    have hx := hw a q ha'.le hq.le
    have he := hl a q (show b ω < s a q ω from ha.trans_le hx.2.1)
    exact hq'.not_ge (he.ge.trans hx.2.2)
  · intro h
    by_contra! hn
    obtain ⟨q,hq,hq'⟩ := EReal.lt_iff_exists_rat_btwn.mp hn
    have h0 : ((0 : ℚ) : ℝ) ≤ τ ω := by simpa using (show (0 : ℝ) ≤ τ ω from L.nonneg (τ ω).property)
    have hx := hw 0 q h0 hq.le
    have he := hc' q
    rw [min_eq_left (hx.1.trans h)] at he
    exact hq'.not_ge (he.trans hx.2.2)

private lemma sigma_le {L : TechSpace} (F : Filtration L.Lvl ‹MeasurableSpace Ω›)
    (l : Ω → L.Lvl) : stopSigma F l ≤ ‹MeasurableSpace Ω› :=
  MeasurableSpace.generateFrom_le fun _ h => (iSup_le F.le) _ h.1

private lemma binaryInt (M : Model Ω) : Integrable M.θ M.P := by
  have : IsProbabilityMeasure M.P := M.isProb
  refine (integrable_const (1 : ℝ)).mono' M.θ_meas.aestronglyMeasurable ?_
  exact Eventually.of_forall fun ω => by rcases M.θ_binary ω with h|h <;> simp [h]

private lemma stopSigmaMeas (F : Filtration L.Lvl ‹MeasurableSpace Ω›) {l : Ω → L.Lvl}
    (hl : IsStopLevel F l) : Measurable[stopSigma F l] l := by
  have h (x : L.Lvl) : MeasurableSet[stopSigma F l] {ω | l ω ≤ x} := by
    have hx (y : L.Lvl) : MeasurableSet[F y] {ω | l ω ≤ y} := by
      simpa using IsStoppingTime.measurableSet_le hl y
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨(le_iSup F x) _ (hx x), fun y => ?_⟩
    have he : {ω | l ω ≤ x} ∩ {ω | l ω ≤ y} = {ω | l ω ≤ min x y} := by ext; simp
    rw [he]
    exact F.mono (min_le_right _ _) _ (hx _)
  suffices he : Measurable[stopSigma F l] (fun ω => (l ω : ℝ)) from he.subtype_mk
  apply measurable_of_Iic
  intro r
  by_cases hn : (L.carrier ∩ Iic r).Nonempty
  · obtain ⟨x,hx,hmax⟩ := (L.isCompact.inter_right isClosed_Iic).exists_isGreatest hn
    let y : L.Lvl := ⟨x,hx.1⟩
    have he : (fun ω => (l ω : ℝ)) ⁻¹' Iic r = {ω | l ω ≤ y} := by
      ext ω
      change (l ω : ℝ) ≤ r ↔ (l ω : ℝ) ≤ x
      exact ⟨fun hw => hmax ⟨(l ω).property,hw⟩, fun hw => hw.trans hx.2⟩
    exact he.symm ▸ h y
  · have he : (fun ω => (l ω : ℝ)) ⁻¹' Iic r = ∅ := by
      ext ω
      exact iff_false_intro fun hw => hn ⟨_, (l ω).property, hw⟩
    rw [he]; simp

private def smoothOn (w : StatePayoff) (L : TechSpace) :=
  ContinuousOn w.good L.carrier ∧ ContinuousOn w.bad L.carrier

private def actual (M : Model Ω) (w : StatePayoff) (l : Ω → L.Lvl) (ω : Ω) : ℝ :=
  w.ind (M.θ ω) (l ω)

private lemma paid (M : Model Ω) (F : Filtration L.Lvl ‹MeasurableSpace Ω›)
    {w : StatePayoff} (hw : smoothOn w L) (l : Ω → L.Lvl) (hl : IsStopLevel F l) :
    Integrable (indRV M F w l) M.P ∧ Integrable (actual M w l) M.P ∧
    payVal M F w l = ∫ ω, actual M w l ω ∂M.P := by
  have : IsProbabilityMeasure M.P := M.isProb
  let b := fun ω => w.bad (l ω)
  let d := fun ω => w.good (l ω) - w.bad (l ω)
  have mb : Measurable b :=
    (hw.2.comp_continuous continuous_subtype_val (fun x : L.Lvl => x.property)).measurable.comp (stopMeas F hl)
  have md : Measurable[stopSigma F l] d :=
    ((hw.1.sub hw.2).comp_continuous continuous_subtype_val (fun x : L.Lvl => x.property)).measurable.comp
      (stopSigmaMeas F hl)
  obtain ⟨x,_,hx⟩ := L.isCompact.exists_isMaxOn L.nonempty hw.2.norm
  obtain ⟨y,_,hy⟩ := L.isCompact.exists_isMaxOn L.nonempty (hw.1.sub hw.2).norm
  have ib : Integrable b M.P := Integrable.of_bound mb.aestronglyMeasurable ‖w.bad x‖
    (Eventually.of_forall fun ω => hx (l ω).property)
  have hd : ∀ᵐ ω ∂M.P, ‖d ω‖ ≤ ‖w.good y - w.bad y‖ := Eventually.of_forall fun ω => hy (l ω).property
  have ad : AEStronglyMeasurable d M.P := (md.mono (sigma_le _ _) le_rfl).aestronglyMeasurable
  have it : Integrable (d * M.θ) M.P := (binaryInt M).bdd_mul ad hd
  have im : Integrable (belief M F l) M.P := integrable_condExp
  have idm : Integrable (d * belief M F l) M.P := im.bdd_mul ad hd
  have e₁ : indRV M F w l = b + d * belief M F l := by
    funext ω
    simp only [indRV, StatePayoff.ind, b, d, Pi.add_apply, Pi.mul_apply]
    ring
  have e₂ : actual M w l = b + d * M.θ := by
    funext ω
    simp only [actual, StatePayoff.ind, b, d, Pi.add_apply, Pi.mul_apply]
    ring
  refine ⟨e₁.symm ▸ ib.add idm, e₂.symm ▸ ib.add it, ?_⟩
  change (∫ ω, indRV M F w l ω ∂M.P) = _
  rw [e₁, e₂]
  simp only [Pi.add_apply, integral_add ib idm, integral_add ib it]
  congr 1
  rw [← integral_condExp (f := d * M.θ) (sigma_le F l)]
  exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left md.stronglyMeasurable it (binaryInt M)).symm

private lemma principalCont (M : Model Ω) (L : TechSpace) : smoothOn M.v L :=
  ⟨M.hv.good_C1.continuousOn.mono L.nonneg, M.hv.bad_C1.continuousOn.mono L.nonneg⟩

private lemma preferenceCont (M : Model Ω) (L : TechSpace) {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) :
    smoothOn u L := by
  obtain ⟨g,_,hg,rfl⟩ := hu
  have cg : Continuous g := continuousOn_univ.mp (hg.continuousOn isOpen_univ)
  exact ⟨cg.comp_continuousOn (principalCont M L).1,cg.comp_continuousOn (principalCont M L).2⟩

private lemma splitSlope (g : ℝ → ℝ) (hg : StrictMono g) (hc : ConvexOn ℝ univ g) :
    ∃ m : ℝ, 0 < m ∧ (∀ x y : ℝ, 0 ≤ x → x ≤ y → m * (y-x) ≤ g y - g x) ∧
      (∀ x y : ℝ, x ≤ y → y ≤ 0 → g y - g x ≤ m * (y-x)) := by
  let A := {r : ℝ | ∃ a b : ℝ, a < b ∧ b ≤ 0 ∧ (g b - g a)/(b-a) = r}
  have h (a b x y : ℝ) (ha : a < b) (hb : b ≤ 0) (hx : 0 ≤ x) (hy : x < y) :
      (g b - g a)/(b-a) ≤ (g y - g x)/(y-x) := by
    rcases (hb.trans hx).eq_or_lt with e|e
    · subst b; exact hc.slope_mono_adjacent (mem_univ _) (mem_univ _) ha hy
    · exact (hc.slope_mono_adjacent (mem_univ _) (mem_univ _) ha e).trans
        (hc.slope_mono_adjacent (mem_univ _) (mem_univ _) e hy)
  have hu (x y : ℝ) (hx : 0 ≤ x) (hy : x < y) : (g y - g x)/(y-x) ∈ upperBounds A := by
    rintro _ ⟨a,b,ha,hb,rfl⟩
    exact h _ _ _ _ ha hb hx hy
  have hb : BddAbove A := ⟨_, hu 0 1 le_rfl zero_lt_one⟩
  have he : (g 0 - g (-1))/(0-(-1)) ∈ A := ⟨-1,0,by norm_num,le_rfl,rfl⟩
  refine ⟨sSup A, lt_of_lt_of_le ?_ (le_csSup hb he), ?_, ?_⟩
  · exact div_pos (sub_pos.mpr (hg (by norm_num))) (by norm_num)
  · intro x y hx hy
    rcases hy.eq_or_lt with rfl|hxy
    · simp
    · exact (le_div_iff₀ (sub_pos.mpr hxy)).mp (csSup_le ⟨_,he⟩ (hu x y hx hxy))
  · intro x y hxy hy
    rcases hxy.eq_or_lt with rfl|hlt
    · simp
    · exact (div_le_iff₀ (sub_pos.mpr hlt)).mp (le_csSup hb ⟨x,y,hlt,hy,rfl⟩)

private lemma welfare (M : Model Ω) (F : Filtration L.Lvl ‹MeasurableSpace Ω›)
    {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) {l b : Ω → L.Lvl}
    (hl : IsStopLevel F l) (hb : IsStopLevel F b) (hle : ∀ᵐ ω ∂M.P, l ω ≤ b ω)
    (h : payVal M F u b ≤ payVal M F u l) : payVal M F M.v b ≤ payVal M F M.v l := by
  obtain ⟨_,il,el⟩ := paid M F (principalCont M L) l hl
  obtain ⟨_,ib,eb⟩ := paid M F (principalCont M L) b hb
  obtain ⟨_,il',el'⟩ := paid M F (preferenceCont M L hu) l hl
  obtain ⟨_,ib',eb'⟩ := paid M F (preferenceCont M L hu) b hb
  rw [el',eb'] at h
  rw [el,eb]
  obtain ⟨g,hg,hc,rfl⟩ := hu
  obtain ⟨m,hm,hpos,hneg⟩ := splitSlope g hg hc
  have hp : ∀ᵐ ω ∂M.P, m * (actual M M.v b ω - actual M M.v l ω) ≤
      actual M (M.v.comp g) b ω - actual M (M.v.comp g) l ω := by
    filter_upwards [hle] with ω hw
    have hx := L.nonneg (l ω).property
    have hy := L.nonneg (b ω).property
    have hz : (0 : ℝ) ∈ Ici 0 := mem_Ici.mpr le_rfl
    rcases M.θ_binary ω with hθ|hθ
    · have h₁ := M.hv.bad_strictAnti.antitoneOn hx hy hw
      have h₂ := (M.hv.bad_strictAnti.antitoneOn hz hx (mem_Ici.mp hx)).trans_eq M.hv.bad_zero
      simp [actual, StatePayoff.ind, StatePayoff.comp, hθ]
      linarith only [hneg _ _ h₁ h₂]
    · have h₁ := M.hv.good_strictMono.monotoneOn hx hy hw
      have h₂ := M.hv.good_zero.symm.le.trans (M.hv.good_strictMono.monotoneOn hz hx (mem_Ici.mp hx))
      simpa [actual, StatePayoff.ind, StatePayoff.comp, hθ] using hpos _ _ h₂ h₁
  have h' := integral_mono_ae ((ib.sub il).const_mul m) (ib'.sub il') hp
  simp only [Pi.sub_apply, integral_const_mul, integral_sub ib il, integral_sub ib' il'] at h'
  by_contra! hn
  linarith only [h, h', mul_pos hm (sub_pos.mpr hn)]

private lemma expectation {P : Measure Ω} {f : Ω → ℝ} (hf : Integrable f P) :
    eExp P (fun ω => (f ω : EReal)) = ((∫ ω, f ω ∂P : ℝ) : EReal) := by
  have hn : ∫⁻ ω, ENNReal.ofReal (-f ω) ∂P ≠ ∞ := hf.neg.lintegral_lt_top.ne
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, EReal.coe_sub,
    EReal.coe_ennreal_toReal hf.lintegral_lt_top.ne, EReal.coe_ennreal_toReal hn]
  simp [eExp, ← EReal.coe_neg, hn]

private lemma expectation_mono {P : Measure Ω} {X Y : Ω → EReal} (h : ∀ᵐ ω ∂P, X ω ≤ Y ω) :
    eExp P X ≤ eExp P Y := by
  have hpos : (∫⁻ ω, (X ω).toENNReal ∂P) ≤ ∫⁻ ω, (Y ω).toENNReal ∂P :=
    lintegral_mono_ae (h.mono fun _ h => EReal.toENNReal_le_toENNReal h)
  have hneg : (∫⁻ ω, (-Y ω).toENNReal ∂P) ≤ ∫⁻ ω, (-X ω).toENNReal ∂P :=
    lintegral_mono_ae (h.mono fun _ h => EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr h))
  unfold eExp
  split
  · exact bot_le
  · rename_i hx
    rw [if_neg (fun he => hx (top_unique (he.ge.trans hneg)))]
    exact add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hpos)
      (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hneg))

private lemma priced {P : Measure Ω} (Y : Ω → ℝ) (hy : Integrable Y P)
    (T : Ω → EReal) (ht : Integrable (fun ω => (T ω).toReal) P)
    (hfin : ∀ᵐ ω ∂P, T ω ≠ ⊤) :
    ((∫ ω, Y ω ∂P : ℝ) : EReal) - ((∫ ω, (T ω).toReal ∂P : ℝ) : EReal) ≤
      eExp P (fun ω => (Y ω : EReal) - T ω) := by
  rw [← EReal.coe_sub, ← integral_sub hy ht,
    ← expectation (f := fun ω => Y ω - (T ω).toReal) (hy.sub ht)]
  apply expectation_mono
  filter_upwards [hfin] with ω hw
  simp only [Pi.sub_apply, EReal.coe_sub]
  by_cases h : T ω = ⊥
  · rw [h, EReal.coe_sub_bot]; exact le_top
  · rw [EReal.coe_toReal hw h]

private lemma topCost {P : Measure Ω} {X : Ω → EReal} {B : Set Ω} (hm : MeasurableSet B)
    (hb : P B ≠ 0) (h : ∀ᵐ ω ∂P, ω ∈ B → X ω = ⊤) :
    (∫⁻ ω, (X ω).toENNReal ∂P) = ∞ := by
  have htop : (∫⁻ ω, B.indicator (fun _ => ∞) ω ∂P) = ∞ := by
    rw [lintegral_indicator hm, setLIntegral_const, ENNReal.top_mul hb]
  apply top_unique
  rw [← htop]
  apply lintegral_mono_ae
  filter_upwards [h] with ω hw
  by_cases hω : ω ∈ B
  · simp [hω,hw hω]
  · simp [hω]

private lemma finiteCost {P : Measure Ω} {Y : Ω → ℝ} {T : Ω → EReal} (hm : Measurable T)
    (h : eExp P (fun ω => (Y ω : EReal) - T ω) ≠ ⊥)
    (h' : eExp P (fun ω => (Y ω : EReal) - T ω) ≠ ⊤) : ∀ᵐ ω ∂P, T ω ≠ ⊥ := by
  have hn : P {ω | T ω = ⊥} = 0 := by
    by_contra hb
    have he : (∫⁻ ω, ((Y ω : EReal) - T ω).toENNReal ∂P) = ∞ := by
      refine topCost (measurableSet_eq_fun hm measurable_const) hb (Eventually.of_forall fun ω hw => ?_)
      rw [show T ω = ⊥ from hw, EReal.coe_sub_bot]
    unfold eExp at h h'
    split at h
    · exact h rfl
    · rename_i hd
      rw [if_neg hd, he] at h'
      exact h' (EReal.top_sub (mt EReal.coe_ennreal_eq_top_iff.mp hd))
  simpa [ae_iff] using hn

private lemma costMeas (S : Setting M L) (φ : L.Lvl → Ω → EReal) (hφ : InPhi_v2 S φ)
    (b : Ω → L.Lvl) (hb : IsStopLevel S.G b) : Measurable (fun ω => φ (b ω) ω) := by
  let l := fun ω => (⟨b ω, leLast (b ω)⟩ : Iic (last L))
  have hl : Measurable l := (stopMeas _ hb).subtype_mk
  have hi : Measurable[‹MeasurableSpace Ω›, S.G (last L)] (id : Ω → Ω) :=
    measurable_id.mono le_rfl (S.G.le _)
  exact (hφ.2.1 (last L)).measurable.comp (hl.prodMk hi)

private lemma agentGuarantee (S : Setting M L) (b : Ω → L.Lvl) (hb : IsStopLevel S.G b)
    (φ : L.Lvl → Ω → EReal) (hφ : InPhi_v2 S φ) (hw : IsLimitWithOption S φ b)
    (hfin : ∀ᵐ ω ∂M.P, φ (b ω) ω < ⊤) (F : Learning S) {u : StatePayoff}
    (hu : u ∈ AgentPrefs M.v) (l : Ω → L.Lvl) (hl : IsLStar S F u φ l) :
    payVal M S.G M.v b ≤ payVal M F.F M.v l := by
  have hb' : IsStopLevel F.F b := fun x => F.finer x _ (hb x)
  have ht := transfers S φ hφ b hb hw l (stopMeas F.F hl.1.1)
  have ib := (paid M F.F (preferenceCont M L hu) b hb').1
  have il := (paid M F.F (preferenceCont M L hu) l hl.1.1).1
  let T := fun ω => φ (b ω) ω
  have it : Integrable (fun ω => (T ω).toReal) M.P := memLp_one_iff_integrable.mp
    (hφ.1.2.2.memLp ⟨b,hb⟩)
  have hlower := priced _ ib T it (hfin.mono fun _ h => h.ne)
  have hopt := hl.1.2 b hb'
  have hn : agentObj S F u φ b ≠ ⊥ := by
    have h₁ := hlower
    rw [← EReal.coe_sub] at h₁
    exact (lt_of_lt_of_le (EReal.bot_lt_coe _) h₁).ne'
  have hnb : agentObj S F u φ l ≠ ⊥ := (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hn) hopt).ne'
  have hle : ∀ᵐ ω ∂M.P, l ω ≤ b ω := by
    have hz : M.P {ω | b ω < l ω} = 0 := by
      by_contra hpos
      let X := fun ω => ((indRV M F.F u l ω : ℝ) : EReal) - φ (l ω) ω
      have ht' : (∫⁻ ω, (-X ω).toENNReal ∂M.P) = ∞ := by
        refine topCost (measurableSet_lt (stopMeas _ hb) (stopMeas _ hl.1.1)) hpos ?_
        filter_upwards [ht] with ω he
        intro h
        simp [X, he.1 h]
      change eExp M.P X ≠ ⊥ at hnb
      exact hnb (if_pos ht')
    simpa [ae_iff] using hz
  rw [(paid M S.G (principalCont M L) b hb).2.2,
    ← (paid M F.F (principalCont M L) b hb').2.2]
  by_cases he : agentObj S F u φ b = ⊤
  · have ho : IsOpt S F u φ b := ⟨hb', fun _ _ => le_top.trans_eq he.symm⟩
    rw [(paid M F.F (principalCont M L) b hb').2.2,
      (paid M F.F (principalCont M L) l hl.1.1).2.2]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [hle,hl.2 _ ho] with ω h₁ h₂
    simp [actual, le_antisymm h₂ h₁]
  apply welfare M F.F hu hl.1.1 hb' hle
  have hbot := finiteCost (P := M.P) (Y := indRV M F.F u b) (costMeas S φ hφ b hb) hn he
  have hupp : agentObj S F u φ l ≤
      ((∫ ω, indRV M F.F u l ω ∂M.P : ℝ) : EReal) - ((∫ ω, (T ω).toReal ∂M.P : ℝ) : EReal) := by
    rw [← EReal.coe_sub, ← integral_sub il it,
      ← expectation (f := fun ω => indRV M F.F u l ω - (T ω).toReal) (il.sub it)]
    apply expectation_mono
    filter_upwards [hfin,hbot,hle,ht] with ω h₁ h₂ h₃ h₄
    simp only [Pi.sub_apply, EReal.coe_sub, T, EReal.coe_toReal h₁.ne h₂]
    exact add_le_add (le_refl (indRV M F.F u l ω : EReal)) (EReal.neg_le_neg_iff.mpr (h₄.2 h₃))
  have h := hlower.trans (hopt.trans hupp)
  rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h
  exact (sub_le_sub_iff_right _).mp h

theorem solution {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (φ : L.Lvl → Ω → EReal) (hφ : InPhi_v2 S φ) (hlwo : IsLimitWithOption S φ ℓbar)
    (hfin : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω < ⊤) :
    SolvesD_v2 S φ := by
  refine ⟨hφ, fun φ' hφ' => ?_⟩
  let G : Learning S := ⟨S.G,S.G_rc,fun _ => le_rfl⟩
  have hu : M.v ∈ AgentPrefs M.v := ⟨id,strictMono_id,convexOn_id convex_univ,rfl⟩
  have he := hφ'.2.2 G M.v hu
  have hupp : worstD S φ' ≤ (payVal M S.G M.v ℓbar : EReal) := by
    refine iInf_le_of_le G (iInf₂_le_of_le M.v hu ?_)
    rw [outcome, if_pos he, lstar, dif_pos he, EReal.coe_le_coe_iff]
    exact hℓbar.1.2 _ he.choose_spec.1.1
  refine hupp.trans (le_iInf fun F => le_iInf₂ fun u h => ?_)
  have hx := hφ.2.2 F u h
  rw [outcome, if_pos hx, lstar, dif_pos hx, EReal.coe_le_coe_iff]
  exact agentGuarantee S ℓbar hℓbar.1.1 φ hφ hlwo hfin F h _ hx.choose_spec
