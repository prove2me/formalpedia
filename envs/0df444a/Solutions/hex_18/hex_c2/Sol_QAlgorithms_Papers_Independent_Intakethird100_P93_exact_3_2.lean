-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P93.exact_3_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:03:08.846559+00:00
-- url     : https://prove2.me/submissions/b3f3cb2e-4a1c-40bb-9264-d4b6b149693b

import Definitions.hex_cf.hex_cd.Def_QAlgorithms_Papers_Independent_Intakethird100_P93

open QAlgorithms.Papers.Independent.Intakethird100.P93

universe u

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

variable (C : CrossedModule G H)


theorem p38_lift_local (htop : Topology.IsInducing (QuotientGroup.kerLift C.t))
    {M : Type u} [TopologicalSpace M] (U : Set M) (hU : IsOpen U) (f : M → H)
    (hf : ContinuousOn f U) (hr : ∀ x ∈ U, f x ∈ C.t.range) (x0 : M) (hx0 : x0 ∈ U) :
    ∃ V : Set M, IsOpen V ∧ x0 ∈ V ∧ V ⊆ U ∧ ∃ σ : M → G, ContinuousOn σ V ∧
      ∀ x ∈ V, C.t (σ x) = f x := by
  classical
  let κ : M → G ⧸ C.t.ker := fun x =>
    if h : f x ∈ C.t.range then QuotientGroup.mk (Classical.choose (MonoidHom.mem_range.mp h)) else 1
  have hκ : ∀ x ∈ U, QuotientGroup.kerLift C.t (κ x) = f x := by
    intro x hx
    have h := hr x hx
    simp only [κ, dif_pos h]
    rw [QuotientGroup.kerLift_mk]
    exact Classical.choose_spec (MonoidHom.mem_range.mp h)
  have hκc : ContinuousOn κ U := by
    rw [htop.continuousOn_iff]
    exact hf.congr (fun x hx => hκ x hx)
  obtain ⟨W, hW, hmem, s, hs⟩ := C.kernel_sections (κ x0)
  have hVo : IsOpen (U ∩ κ ⁻¹' W) := hκc.isOpen_inter_preimage hU hW
  refine ⟨U ∩ κ ⁻¹' W, hVo, ⟨hx0, hmem⟩, Set.inter_subset_left, fun x => if h : κ x ∈ W then s ⟨κ x, h⟩ else 1, ?_, ?_⟩
  · have hc : Continuous (fun z : (U ∩ κ ⁻¹' W : Set M) => s ⟨κ z.1, z.2.2⟩) := by
      refine s.continuous.comp (Continuous.subtype_mk ?_ _)
      exact (hκc.mono (Set.inter_subset_left : U ∩ κ ⁻¹' W ⊆ U)).comp_continuous continuous_subtype_val (fun z => z.2)
    rw [continuousOn_iff_continuous_domRestrict]
    convert hc using 1
    funext z
    show (if h : κ z.1 ∈ W then s ⟨κ z.1, h⟩ else 1) = s ⟨κ z.1, z.2.2⟩
    rw [dif_pos (show κ z.1 ∈ W from z.2.2)]
  · rintro x ⟨hxU, hxW⟩
    show C.t (if h : κ x ∈ W then s ⟨κ x, h⟩ else 1) = f x
    rw [dif_pos (show κ x ∈ W from hxW)]
    have := hs ⟨κ x, hxW⟩
    have h2 : QuotientGroup.kerLift C.t (QuotientGroup.mk (s ⟨κ x, hxW⟩)) = f x := by
      rw [show (QuotientGroup.mk (s ⟨κ x, hxW⟩) : G ⧸ C.t.ker) = κ x from this]
      exact hκ x hxU
    rwa [QuotientGroup.kerLift_mk] at h2

theorem p38_trans {K M Q : Type u} [Group K] [TopologicalSpace K]
    [TopologicalSpace M] [TopologicalSpace Q] (R : PrincipalBundle K M Q) (q q' : Q)
    (hq : R.proj q = R.proj q') : ∃ a, q' = R.right.act q a := by
  obtain ⟨U, hU, hmU, e, he1, he2⟩ := R.local_trivial (R.proj q)
  have hp : R.proj q ∈ U := hmU
  have hp' : R.proj q' ∈ U := hq ▸ hp
  refine ⟨((e ⟨q, hp⟩).2)⁻¹ * (e ⟨q', hp'⟩).2, ?_⟩
  have hpa : R.proj (R.right.act q (((e ⟨q, hp⟩).2)⁻¹ * (e ⟨q', hp'⟩).2)) ∈ U := by
    rw [R.proj_act]; exact hp
  have h1 := he2 ⟨q, hp⟩ _ hpa
  have h2 : e ⟨R.right.act q (((e ⟨q, hp⟩).2)⁻¹ * (e ⟨q', hp'⟩).2), hpa⟩ = e ⟨q', hp'⟩ := by
    rw [h1]
    refine Prod.ext (Subtype.ext ?_) ?_
    · show ((e ⟨q, hp⟩).1 : M) = ((e ⟨q', hp'⟩).1 : M)
      rw [he1, he1]; exact hq
    · simp
  have := e.injective h2
  exact (congrArg Subtype.val this).symm

theorem p38_free {K M Q : Type u} [Group K] [TopologicalSpace K]
    [TopologicalSpace M] [TopologicalSpace Q] (R : PrincipalBundle K M Q) (q : Q) (a b : K)
    (hab : R.right.act q a = R.right.act q b) : a = b := by
  obtain ⟨U, hU, hmU, e, he1, he2⟩ := R.local_trivial (R.proj q)
  have hp : R.proj q ∈ U := hmU
  have hpa : R.proj (R.right.act q a) ∈ U := by rw [R.proj_act]; exact hp
  have hpb : R.proj (R.right.act q b) ∈ U := by rw [R.proj_act]; exact hp
  have h1 := he2 ⟨q, hp⟩ a hpa
  have h2 := he2 ⟨q, hp⟩ b hpb
  have h3 : e ⟨R.right.act q a, hpa⟩ = e ⟨R.right.act q b, hpb⟩ := by
    congr 2
  rw [h1, h2] at h3
  exact mul_left_cancel (Prod.ext_iff.mp h3).2

variable {M P : Type u} [TopologicalSpace M] [TopologicalSpace P]

theorem p38_tker (h : H) (k : G) (hk : C.t k = 1) : C.t (C.alpha h k) = 1 := by
  rw [C.boundary_action, hk]; simp

/-- the twisted action of the kernel -/
def p38tw (h : H) (k : C.t.ker) : C.t.ker :=
  ⟨C.alpha h⁻¹ k.1, p38_tker C _ _ k.2⟩

abbrev P38Q (B : Bibundle C M P) (lift : C(M, H)) : Type u :=
  {p : P // B.psi p = lift (B.bundle.proj p)}

def p38act (B : Bibundle C M P) (lift : C(M, H)) (q : P38Q C B lift) (k : C.t.ker) :
    P38Q C B lift :=
  ⟨B.bundle.right.act q.1 (p38tw C (lift (B.bundle.proj q.1)) k).1, by
    rw [B.equivariant, B.bundle.proj_act, q.2]
    have := p38_tker C (lift (B.bundle.proj q.1))⁻¹ k.1 k.2
    show _ * C.t (C.alpha _ k.1) = _
    rw [this, mul_one]⟩

theorem p38act_cont (B : Bibundle C M P) (lift : C(M, H)) :
    Continuous (fun z : P38Q C B lift × C.t.ker => p38act C B lift z.1 z.2) := by
  apply Continuous.subtype_mk
  have c1 : Continuous (fun z : P38Q C B lift × C.t.ker => z.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have c2 : Continuous (fun z : P38Q C B lift × C.t.ker =>
      C.alpha (lift (B.bundle.proj z.1.1))⁻¹ z.2.1) := by
    have : Continuous (fun z : P38Q C B lift × C.t.ker =>
        ((lift (B.bundle.proj z.1.1))⁻¹, z.2.1)) :=
      ((lift.continuous.comp (B.bundle.proj.continuous.comp c1)).inv).prodMk
        (continuous_subtype_val.comp continuous_snd)
    exact C.continuous_alpha.comp this
  exact B.bundle.right.continuous_act.comp (c1.prodMk c2)

def p38RA (B : Bibundle C M P) (lift : C(M, H)) : RightAction C.t.ker (P38Q C B lift) where
  act := p38act C B lift
  continuous_act := p38act_cont C B lift
  act_one := by
    intro q
    apply Subtype.ext
    show B.bundle.right.act q.1 (C.alpha _ (1 : C.t.ker).1) = q.1
    simp [B.bundle.right.act_one]
  act_mul := by
    intro q k k'
    apply Subtype.ext
    show B.bundle.right.act (B.bundle.right.act q.1 _) _ = B.bundle.right.act q.1 _
    rw [B.bundle.right.act_mul]
    have hp : B.bundle.proj (p38act C B lift q k).1 = B.bundle.proj q.1 := B.bundle.proj_act _ _
    rw [hp]
    simp [p38tw]

abbrev P38I (B : Bibundle C M P) (lift : C(M, H)) : Type u :=
  Quot (fun a b : P38Q C B lift × G => ∃ k : C.t.ker,
    b.1 = p38act C B lift a.1 k ∧ b.2 = k.val⁻¹ * a.2)

theorem p38_alpha_inv (h : H) (x : G) : C.alpha h⁻¹ (C.alpha h x) = x := by
  rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl

theorem p38_alpha_inv' (h : H) (x : G) : C.alpha h (C.alpha h⁻¹ x) = x := by
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl

def p38E (B : Bibundle C M P) (lift : C(M, H)) : P38I C B lift → P :=
  Quot.lift (fun z : P38Q C B lift × G =>
      B.bundle.right.act z.1.1 (C.alpha (lift (B.bundle.proj z.1.1))⁻¹ z.2)) (by
    rintro a b ⟨k, hk1, hk2⟩
    have hp : B.bundle.proj b.1.1 = B.bundle.proj a.1.1 := by
      rw [hk1]; exact B.bundle.proj_act _ _
    show B.bundle.right.act a.1.1 (C.alpha (lift (B.bundle.proj a.1.1))⁻¹ a.2) =
      B.bundle.right.act b.1.1 (C.alpha (lift (B.bundle.proj b.1.1))⁻¹ b.2)
    rw [hp, hk2, hk1]
    show _ = B.bundle.right.act (B.bundle.right.act a.1.1 _) _
    rw [B.bundle.right.act_mul]
    simp [p38tw])

theorem p38E_cont (B : Bibundle C M P) (lift : C(M, H)) : Continuous (p38E C B lift) := by
  apply continuous_quot_lift
  have c1 : Continuous (fun z : P38Q C B lift × G => z.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have c2 : Continuous (fun z : P38Q C B lift × G =>
      C.alpha (lift (B.bundle.proj z.1.1))⁻¹ z.2) := by
    have : Continuous (fun z : P38Q C B lift × G =>
        ((lift (B.bundle.proj z.1.1))⁻¹, z.2)) :=
      ((lift.continuous.comp (B.bundle.proj.continuous.comp c1)).inv).prodMk continuous_snd
    exact C.continuous_alpha.comp this
  exact B.bundle.right.continuous_act.comp (c1.prodMk c2)

theorem p38_local (htop : Topology.IsInducing (QuotientGroup.kerLift C.t))
    (B : Bibundle C M P) (lift : C(M, H))
    (hlift : ∀ p, typeProjection C (lift (B.bundle.proj p)) = typeProjection C (B.psi p))
    (m0 : M) :
    ∃ V : Set M, IsOpen V ∧ m0 ∈ V ∧
      (∃ e : {q : P38Q C B lift // B.bundle.proj q.1 ∈ V} ≃ₜ V × C.t.ker,
        (∀ q, (e q).1.val = B.bundle.proj q.1.1) ∧
        ∀ q k hq, e ⟨p38act C B lift q.1 k, hq⟩ = ((e q).1, (e q).2 * k)) ∧
      (∃ L : {p : P // B.bundle.proj p ∈ V} → P38I C B lift, Continuous L ∧
        ∀ p, p38E C B lift (L p) = p.1) := by
  classical
  obtain ⟨U, hU, hm0, c, hc1, hc2⟩ := B.bundle.local_trivial m0
  let sU : C(U, P) := ⟨fun x => (c.symm (x, 1)).val, by fun_prop⟩
  have hsp : ∀ x : U, B.bundle.proj (sU x) = x.val := by
    intro x
    have := hc1 ((c.symm (x, 1)))
    rw [c.apply_symm_apply] at this
    exact this.symm
  have hsU : ∀ (x : U), c ⟨sU x, by rw [hsp]; exact x.2⟩ = (x, 1) := fun x =>
    c.apply_symm_apply (x, 1)
  have hdec : ∀ (p : P) (hp : B.bundle.proj p ∈ U),
      p = B.bundle.right.act (sU ⟨B.bundle.proj p, hp⟩) (c ⟨p, hp⟩).2 := by
    intro p hp
    have h1 := hsU ⟨B.bundle.proj p, hp⟩
    have hpa : B.bundle.proj (B.bundle.right.act (sU ⟨B.bundle.proj p, hp⟩) (c ⟨p, hp⟩).2) ∈ U := by
      rw [B.bundle.proj_act, hsp]; exact hp
    have h2 := hc2 ⟨sU ⟨B.bundle.proj p, hp⟩, by rw [hsp]; exact hp⟩ (c ⟨p, hp⟩).2 hpa
    have h3 : c ⟨B.bundle.right.act (sU ⟨B.bundle.proj p, hp⟩) (c ⟨p, hp⟩).2, hpa⟩ = c ⟨p, hp⟩ := by
      rw [h2]
      show ((c ⟨sU ⟨B.bundle.proj p, hp⟩, _⟩).1, (c ⟨sU ⟨B.bundle.proj p, hp⟩, _⟩).2 * (c ⟨p, hp⟩).2) = _
      rw [h1]
      refine Prod.ext (Subtype.ext ?_) (by simp)
      show B.bundle.proj p = ((c ⟨p, hp⟩).1 : M)
      rw [hc1]
    exact (congrArg Subtype.val (c.injective h3)).symm
  -- the function to lift
  let f : M → H := fun m => if h : m ∈ U then (B.psi (sU ⟨m, h⟩))⁻¹ * lift m else 1
  have hfc : ContinuousOn f U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous (fun z : U => (B.psi (sU z))⁻¹ * lift z.1) :=
      (B.psi.continuous.comp sU.continuous).inv.mul (lift.continuous.comp continuous_subtype_val)
    convert this using 1
    funext z
    show (if h : z.1 ∈ U then (B.psi (sU ⟨z.1, h⟩))⁻¹ * lift z.1 else 1) = _
    rw [dif_pos z.2]
  have hfr : ∀ m ∈ U, f m ∈ C.t.range := by
    intro m hm
    have h1 := hlift (sU ⟨m, hm⟩)
    rw [hsp] at h1
    have h2 : (QuotientGroup.mk (B.psi (sU ⟨m, hm⟩)) : H ⧸ C.t.range) = QuotientGroup.mk (lift m) := h1.symm
    have h3 := QuotientGroup.eq.mp h2
    show (if h : m ∈ U then (B.psi (sU ⟨m, h⟩))⁻¹ * lift m else 1) ∈ C.t.range
    rw [dif_pos hm]
    exact h3
  obtain ⟨V, hV, hm0V, hVU, σ, hσ, hσt⟩ := p38_lift_local C htop U hU f hfc hfr m0 hm0
  have hlm : ∀ (m : M) (hm : m ∈ V),
      lift m = B.psi (sU ⟨m, hVU hm⟩) * C.t (σ m) := by
    intro m hm
    rw [hσt m hm]
    show lift m = B.psi (sU ⟨m, hVU hm⟩) * (if h : m ∈ U then (B.psi (sU ⟨m, h⟩))⁻¹ * lift m else 1)
    rw [dif_pos (hVU hm)]; simp
  have hker : ∀ (q : {q : P38Q C B lift // B.bundle.proj q.1 ∈ V}),
      C.t (C.alpha (lift (B.bundle.proj q.1.1))
        ((σ (B.bundle.proj q.1.1))⁻¹ * (c ⟨q.1.1, hVU q.2⟩).2)) = 1 := by
    intro q
    have hp := hVU q.2
    have e1 := B.equivariant (sU ⟨B.bundle.proj q.1.1, hp⟩) (c ⟨q.1.1, hp⟩).2
    rw [← hdec q.1.1 hp] at e1
    have e2 := q.1.2
    have e3 := hlm _ q.2
    have e4 : C.t (c ⟨q.1.1, hp⟩).2 = C.t (σ (B.bundle.proj q.1.1)) := by
      apply mul_left_cancel (a := B.psi (sU ⟨B.bundle.proj q.1.1, hp⟩))
      rw [← e1, e2, e3]
    rw [C.boundary_action, map_mul, map_inv, e4]; simp
  have hmemQ : ∀ (m : M) (hm : m ∈ V) (a : G), C.t a = C.t (σ m) →
      B.psi (B.bundle.right.act (sU ⟨m, hVU hm⟩) a) =
        lift (B.bundle.proj (B.bundle.right.act (sU ⟨m, hVU hm⟩) a)) := by
    intro m hm a ha
    rw [B.equivariant, B.bundle.proj_act, hsp, ha]
    exact (hlm m hm).symm
  have hcact : ∀ (x : U) (a : G) (hp : B.bundle.proj (B.bundle.right.act (sU x) a) ∈ U),
      (c ⟨B.bundle.right.act (sU x) a, hp⟩).2 = a := by
    intro x a hp
    have h0 : B.bundle.proj (sU x) ∈ U := by rw [hsp]; exact x.2
    have h2 := hc2 ⟨sU x, h0⟩ a hp
    have h1 := hsU x
    rw [h2]
    show (c ⟨sU x, h0⟩).2 * a = a
    rw [h1]; simp
  let Fm : {q : P38Q C B lift // B.bundle.proj q.1 ∈ V} → V × C.t.ker := fun q =>
    (⟨B.bundle.proj q.1.1, q.2⟩,
     ⟨C.alpha (lift (B.bundle.proj q.1.1))
        ((σ (B.bundle.proj q.1.1))⁻¹ * (c ⟨q.1.1, hVU q.2⟩).2), hker q⟩)
  let Gm : V × C.t.ker → {q : P38Q C B lift // B.bundle.proj q.1 ∈ V} := fun x =>
    ⟨⟨B.bundle.right.act (sU ⟨x.1.1, hVU x.1.2⟩) (σ x.1.1 * C.alpha (lift x.1.1)⁻¹ x.2.1),
      hmemQ x.1.1 x.1.2 _ (by rw [map_mul, p38_tker C _ _ x.2.2, mul_one])⟩,
      by
        show B.bundle.proj (B.bundle.right.act _ _) ∈ V
        rw [B.bundle.proj_act, hsp]; exact x.1.2⟩
  have hGp : ∀ x, B.bundle.proj (Gm x).1.1 = x.1.1 := by
    intro x
    show B.bundle.proj (B.bundle.right.act _ _) = _
    rw [B.bundle.proj_act, hsp]
  have cP : Continuous (fun q : {q : P38Q C B lift // B.bundle.proj q.1 ∈ V} =>
      B.bundle.proj q.1.1) :=
    B.bundle.proj.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
  have cFm : Continuous Fm := by
    have cσ : Continuous (fun q : {q : P38Q C B lift // B.bundle.proj q.1 ∈ V} =>
        σ (B.bundle.proj q.1.1)) := hσ.comp_continuous cP (fun q => q.2)
    have cc : Continuous (fun q : {q : P38Q C B lift // B.bundle.proj q.1 ∈ V} =>
        (c ⟨q.1.1, hVU q.2⟩).2) :=
      (c.continuous.comp (Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_subtype_val) _)).snd
    refine Continuous.prodMk (Continuous.subtype_mk cP _) (Continuous.subtype_mk ?_ _)
    exact C.continuous_alpha.comp ((lift.continuous.comp cP).prodMk (cσ.inv.mul cc))
  have cGm : Continuous Gm := by
    have cx : Continuous (fun x : V × C.t.ker => (⟨x.1.1, hVU x.1.2⟩ : U)) :=
      Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _
    have cσ' : Continuous (fun x : V × C.t.ker => σ x.1.1) :=
      hσ.comp_continuous (continuous_subtype_val.comp continuous_fst) (fun x => x.1.2)
    have cα : Continuous (fun x : V × C.t.ker => C.alpha (lift x.1.1)⁻¹ x.2.1) :=
      C.continuous_alpha.comp (((lift.continuous.comp
        (continuous_subtype_val.comp continuous_fst)).inv).prodMk
        (continuous_subtype_val.comp continuous_snd))
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact B.bundle.right.continuous_act.comp ((sU.continuous.comp cx).prodMk (cσ'.mul cα))
  have hFG : ∀ q, Gm (Fm q) = q := by
    intro q
    apply Subtype.ext; apply Subtype.ext
    show B.bundle.right.act (sU ⟨B.bundle.proj q.1.1, _⟩) (σ (B.bundle.proj q.1.1) *
      C.alpha (lift (B.bundle.proj q.1.1))⁻¹ (C.alpha (lift (B.bundle.proj q.1.1))
        ((σ (B.bundle.proj q.1.1))⁻¹ * (c ⟨q.1.1, hVU q.2⟩).2))) = q.1.1
    rw [p38_alpha_inv, mul_inv_cancel_left]
    exact (hdec q.1.1 (hVU q.2)).symm
  have hGF : ∀ x, Fm (Gm x) = x := by
    intro x
    refine Prod.ext (Subtype.ext (hGp x)) (Subtype.ext ?_)
    show C.alpha (lift (B.bundle.proj (Gm x).1.1))
      ((σ (B.bundle.proj (Gm x).1.1))⁻¹ * (c ⟨(Gm x).1.1, hVU (Gm x).2⟩).2) = x.2.1
    have h1 : (c ⟨(Gm x).1.1, hVU (Gm x).2⟩).2 = σ x.1.1 * C.alpha (lift x.1.1)⁻¹ x.2.1 :=
      hcact ⟨x.1.1, hVU x.1.2⟩ _ _
    rw [h1, hGp x, inv_mul_cancel_left, p38_alpha_inv']
  refine ⟨V, hV, hm0V, ⟨⟨⟨Fm, Gm, hFG, hGF⟩, cFm, cGm⟩, fun q => rfl, ?_⟩, ?_⟩
  · intro q k hq
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact B.bundle.proj_act _ _
    · have hpr : B.bundle.proj (p38act C B lift q.1 k).1 = B.bundle.proj q.1.1 :=
        B.bundle.proj_act _ _
      have e : (c ⟨(p38act C B lift q.1 k).1, hVU hq⟩).2 =
          (c ⟨q.1.1, hVU q.2⟩).2 * (C.alpha (lift (B.bundle.proj q.1.1))⁻¹ k.1) :=
        congrArg Prod.snd (hc2 ⟨q.1.1, hVU q.2⟩ _ _)
      show C.alpha (lift (B.bundle.proj (p38act C B lift q.1 k).1))
        ((σ (B.bundle.proj (p38act C B lift q.1 k).1))⁻¹ *
          (c ⟨(p38act C B lift q.1 k).1, hVU hq⟩).2) =
        C.alpha (lift (B.bundle.proj q.1.1)) ((σ (B.bundle.proj q.1.1))⁻¹ *
          (c ⟨q.1.1, hVU q.2⟩).2) * k.1
      rw [e, hpr, ← mul_assoc, map_mul, p38_alpha_inv']
  · let L : {p : P // B.bundle.proj p ∈ V} → P38I C B lift := fun p =>
      Quot.mk _ (⟨B.bundle.right.act (sU ⟨B.bundle.proj p.1, hVU p.2⟩) (σ (B.bundle.proj p.1)),
        hmemQ _ p.2 _ rfl⟩,
        C.alpha (lift (B.bundle.proj p.1)) ((σ (B.bundle.proj p.1))⁻¹ *
          (c ⟨p.1, hVU p.2⟩).2))
    refine ⟨L, ?_, ?_⟩
    · have cP' : Continuous (fun p : {p : P // B.bundle.proj p ∈ V} => B.bundle.proj p.1) :=
        B.bundle.proj.continuous.comp continuous_subtype_val
      have cx : Continuous (fun p : {p : P // B.bundle.proj p ∈ V} =>
          (⟨B.bundle.proj p.1, hVU p.2⟩ : U)) := Continuous.subtype_mk cP' _
      have cσ : Continuous (fun p : {p : P // B.bundle.proj p ∈ V} =>
          σ (B.bundle.proj p.1)) := hσ.comp_continuous cP' (fun p => p.2)
      have cc : Continuous (fun p : {p : P // B.bundle.proj p ∈ V} =>
          (c ⟨p.1, hVU p.2⟩).2) :=
        (c.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)).snd
      apply continuous_quot_mk.comp
      refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
      · exact B.bundle.right.continuous_act.comp ((sU.continuous.comp cx).prodMk cσ)
      · exact C.continuous_alpha.comp ((lift.continuous.comp cP').prodMk (cσ.inv.mul cc))
    · intro p
      show B.bundle.right.act (B.bundle.right.act (sU ⟨B.bundle.proj p.1, hVU p.2⟩)
        (σ (B.bundle.proj p.1)))
        (C.alpha (lift (B.bundle.proj (B.bundle.right.act (sU ⟨B.bundle.proj p.1, hVU p.2⟩)
        (σ (B.bundle.proj p.1)))))⁻¹ (C.alpha (lift (B.bundle.proj p.1))
          ((σ (B.bundle.proj p.1))⁻¹ * (c ⟨p.1, hVU p.2⟩).2))) = p.1
      rw [B.bundle.proj_act, hsp]
      show B.bundle.right.act (B.bundle.right.act (sU ⟨B.bundle.proj p.1, hVU p.2⟩)
        (σ (B.bundle.proj p.1))) (C.alpha (lift (B.bundle.proj p.1))⁻¹
          (C.alpha (lift (B.bundle.proj p.1))
          ((σ (B.bundle.proj p.1))⁻¹ * (c ⟨p.1, hVU p.2⟩).2))) = p.1
      rw [p38_alpha_inv, B.bundle.right.act_mul, mul_inv_cancel_left]
      exact (hdec p.1 (hVU p.2)).symm

def p38R (htop : Topology.IsInducing (QuotientGroup.kerLift C.t))
    (B : Bibundle C M P) (lift : C(M, H))
    (hlift : ∀ p, typeProjection C (lift (B.bundle.proj p)) = typeProjection C (B.psi p)) :
    PrincipalBundle C.t.ker M (P38Q C B lift) where
  right := p38RA C B lift
  proj := ⟨fun q => B.bundle.proj q.1, B.bundle.proj.continuous.comp continuous_subtype_val⟩
  proj_act := fun q k => B.bundle.proj_act _ _
  local_trivial := by
    intro m0
    obtain ⟨V, hV, hm, ⟨e, he1, he2⟩, _⟩ := p38_local C htop B lift hlift m0
    exact ⟨V, hV, hm, e, he1, fun p k hp => he2 p k hp⟩

theorem p38E_bij (B : Bibundle C M P) (lift : C(M, H))
    (hlift : ∀ p, typeProjection C (lift (B.bundle.proj p)) = typeProjection C (B.psi p)) :
    Function.Bijective (p38E C B lift) := by
  constructor
  · intro x y hxy
    induction x using Quot.ind with
    | mk z =>
    induction y using Quot.ind with
    | mk z' =>
    obtain ⟨q, g⟩ := z
    obtain ⟨q', g'⟩ := z'
    have hE : B.bundle.right.act q.1 (C.alpha (lift (B.bundle.proj q.1))⁻¹ g) =
        B.bundle.right.act q'.1 (C.alpha (lift (B.bundle.proj q'.1))⁻¹ g') := hxy
    have hpq : B.bundle.proj q'.1 = B.bundle.proj q.1 := by
      have := congrArg B.bundle.proj hE
      rw [B.bundle.proj_act, B.bundle.proj_act] at this
      exact this.symm
    obtain ⟨y, hy⟩ := p38_trans B.bundle q.1 q'.1 hpq.symm
    have hty : C.t y = 1 := by
      have e1 := q'.2
      rw [hy, B.equivariant, q.2, B.bundle.proj_act] at e1
      simpa using e1
    rw [hpq] at hE
    rw [hy, B.bundle.right.act_mul] at hE
    have hE2 := p38_free B.bundle q.1 _ _ hE
    -- hE2 : α h⁻¹ g = y * α h⁻¹ g'
    apply Quot.sound
    refine ⟨⟨C.alpha (lift (B.bundle.proj q.1)) y, p38_tker C _ _ hty⟩, ?_, ?_⟩
    · apply Subtype.ext
      show q'.1 = B.bundle.right.act q.1 (C.alpha (lift (B.bundle.proj q.1))⁻¹
        (C.alpha (lift (B.bundle.proj q.1)) y))
      rw [p38_alpha_inv]; exact hy
    · show g' = (C.alpha (lift (B.bundle.proj q.1)) y)⁻¹ * g
      have := congrArg (C.alpha (lift (B.bundle.proj q.1))) hE2
      rw [p38_alpha_inv', map_mul, p38_alpha_inv'] at this
      rw [this]; simp
  · intro p
    have h1 := hlift p
    have h2 : (QuotientGroup.mk (lift (B.bundle.proj p)) : H ⧸ C.t.range) =
      QuotientGroup.mk (B.psi p) := h1
    obtain ⟨x, hx⟩ := MonoidHom.mem_range.mp (QuotientGroup.eq.mp h2)
    let q : P38Q C B lift := ⟨B.bundle.right.act p x⁻¹, by
      rw [B.equivariant, B.bundle.proj_act, map_inv, hx]; simp⟩
    refine ⟨Quot.mk _ (q, C.alpha (lift (B.bundle.proj p)) x), ?_⟩
    show B.bundle.right.act q.1 (C.alpha (lift (B.bundle.proj q.1))⁻¹
      (C.alpha (lift (B.bundle.proj p)) x)) = p
    have : B.bundle.proj q.1 = B.bundle.proj p := B.bundle.proj_act _ _
    rw [this, p38_alpha_inv]
    show B.bundle.right.act (B.bundle.right.act p x⁻¹) x = p
    rw [B.bundle.right.act_mul]; simp [B.bundle.right.act_one]

theorem p38_main (htop : Topology.IsInducing (QuotientGroup.kerLift C.t))
    {M P : Type u} [TopologicalSpace M] [TopologicalSpace P]
    (B : Bibundle C M P) (lift : C(M, H))
    (hlift : ∀ p, typeProjection C (lift (B.bundle.proj p)) =
      typeProjection C (B.psi p)) :
    ∃ Q : TopCat.{u},
      ∃ R : PrincipalBundle C.t.ker M Q,
        ∃ e : IotaSpace C R ≃ₜ P,
          (∀ q g, B.bundle.proj (e (iotaClass C R q g)) = R.proj q) ∧
          (∀ q g k, e (iotaClass C R q
            (g * C.alpha (lift (R.proj q)) k)) =
            B.bundle.right.act (e (iotaClass C R q g)) k) ∧
          ∀ q g, B.psi (e (iotaClass C R q g)) =
            C.t g * lift (R.proj q) := by
  have hbij := p38E_bij C B lift hlift
  let E := Equiv.ofBijective (p38E C B lift) hbij
  have hsymm : Continuous E.symm := by
    rw [continuous_iff_continuousAt]
    intro p
    obtain ⟨V, hV, hm, _, L, hL, hEL⟩ := p38_local C htop B lift hlift (B.bundle.proj p)
    have hN : IsOpen (B.bundle.proj ⁻¹' V) := hV.preimage B.bundle.proj.continuous
    apply ContinuousOn.continuousAt _ (hN.mem_nhds hm)
    rw [continuousOn_iff_continuous_domRestrict]
    have : (B.bundle.proj ⁻¹' V).domRestrict E.symm = L := by
      funext z
      show E.symm z.1 = L z
      rw [Equiv.symm_apply_eq]
      exact (hEL z).symm
    rw [this]; exact hL
  let Eh : P38I C B lift ≃ₜ P := ⟨E, p38E_cont C B lift, hsymm⟩
  refine ⟨TopCat.of (P38Q C B lift), p38R C htop B lift hlift, Eh, ?_, ?_, ?_⟩
  · intro q g
    exact B.bundle.proj_act _ _
  · intro q g k
    show B.bundle.right.act q.1 (C.alpha (lift (B.bundle.proj q.1))⁻¹
        (g * C.alpha (lift (B.bundle.proj q.1)) k)) =
      B.bundle.right.act (B.bundle.right.act q.1 (C.alpha (lift (B.bundle.proj q.1))⁻¹ g)) k
    rw [B.bundle.right.act_mul, map_mul, p38_alpha_inv]
  · intro q g
    show B.psi (B.bundle.right.act q.1 (C.alpha (lift (B.bundle.proj q.1))⁻¹ g)) =
      C.t g * lift (B.bundle.proj q.1)
    rw [B.equivariant, q.2, C.boundary_action]
    simp only [inv_inv, map_inv]
    group

theorem p38_iota_eq {M Q : Type u} [TopologicalSpace M] [TopologicalSpace Q]
    (R : PrincipalBundle C.t.ker M Q) {a b : Q × G}
    (h : iotaClass C R a.1 a.2 = iotaClass C R b.1 b.2) :
    ∃ k : C.t.ker, b.1 = R.right.act a.1 k ∧ b.2 = k.val⁻¹ * a.2 := by
  have key : ∀ x y : Q × G, Relation.EqvGen (fun a b : Q × G => ∃ k : C.t.ker,
      b.1 = R.right.act a.1 k ∧ b.2 = k.val⁻¹ * a.2) x y →
      ∃ k : C.t.ker, y.1 = R.right.act x.1 k ∧ y.2 = k.val⁻¹ * x.2 := by
    intro x y hxy
    induction hxy with
    | rel x y h => exact h
    | refl x => exact ⟨1, by simp [R.right.act_one]⟩
    | symm x y _ ih =>
      obtain ⟨k, h1, h2⟩ := ih
      refine ⟨k⁻¹, ?_, ?_⟩
      · rw [h1, R.right.act_mul]; simp [R.right.act_one]
      · rw [h2]; simp
    | trans x y z _ _ ih1 ih2 =>
      obtain ⟨k, h1, h2⟩ := ih1
      obtain ⟨k', h1', h2'⟩ := ih2
      refine ⟨k * k', ?_, ?_⟩
      · rw [h1', h1, R.right.act_mul]
      · rw [h2', h2]; simp [mul_assoc]
  exact key a b (Quot.eqvGen_exact h)

theorem p38_exact32 (htop : Topology.IsInducing (QuotientGroup.kerLift C.t))
    {M : Type u} [TopologicalSpace M] :
    (∀ (Q R : TopCat.{u}) (B : PrincipalBundle C.t.ker M Q)
      (D : PrincipalBundle C.t.ker M R), Function.Injective (iotaHom C B D)) ∧
    (∀ (P : TopCat.{u}) (B : Bibundle C M P),
      HasUnitType C B ↔ ∃ (Q : TopCat.{u}) (R : PrincipalBundle C.t.ker M Q),
        IotaToBibundleIsomorphic C R B) := by
  refine ⟨?_, ?_⟩
  · intro Q R B D f f' hff
    have hmap : ∀ q, f.map q = f'.map q := by
      intro q
      have h1 := congrFun hff (iotaClass C B q 1)
      obtain ⟨k, hk1, hk2⟩ := p38_iota_eq C D (a := (f.map q, 1)) (b := (f'.map q, 1)) h1
      have : k = 1 := by
        have : (k : G) = 1 := by simpa using hk2.symm
        exact Subtype.ext this
      rw [this] at hk1
      simpa [D.right.act_one] using hk1.symm
    cases f; cases f'
    congr
    exact ContinuousMap.ext hmap
  · intro P B
    constructor
    · intro hU
      have hl : ∀ p, typeProjection C ((ContinuousMap.const M (1 : H)) (B.bundle.proj p)) =
          typeProjection C (B.psi p) := fun p => (hU p).symm
      obtain ⟨Q, R, e, h1, h2, h3⟩ := p38_main C htop B (ContinuousMap.const M (1 : H)) hl
      refine ⟨Q, R, e, h1, ?_, ?_⟩
      · intro q g k
        have := h2 q g k
        simpa using this
      · intro q g
        have := h3 q g
        simpa using this
    · rintro ⟨Q, R, e, h1, h2, h3⟩ p
      obtain ⟨z, rfl⟩ := e.surjective p
      induction z using Quot.ind with
      | mk z =>
        obtain ⟨q, g⟩ := z
        have := h3 q g
        show typeProjection C (B.psi (e (iotaClass C R q g))) = unitType C
        rw [this]
        simp only [typeProjection, unitType]
        rw [QuotientGroup.eq]
        simp

theorem solution (htop : Topology.IsInducing (QuotientGroup.kerLift C.t))
    {M : Type u} [TopologicalSpace M] :
    (∀ (Q R : TopCat.{u}) (B : PrincipalBundle C.t.ker M Q)
      (D : PrincipalBundle C.t.ker M R), Function.Injective (iotaHom C B D)) ∧
    (∀ (P : TopCat.{u}) (B : Bibundle C M P),
      HasUnitType C B ↔ ∃ (Q : TopCat.{u}) (R : PrincipalBundle C.t.ker M Q),
        IotaToBibundleIsomorphic C R B) :=
  p38_exact32 C htop
