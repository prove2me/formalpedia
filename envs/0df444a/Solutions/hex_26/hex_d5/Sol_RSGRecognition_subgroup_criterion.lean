-- Prove2me | solution 1 for RSGRecognition.subgroup_criterion
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:57:29.718806+00:00
-- url     : https://prove2.me/submissions/70337be3-6e2c-4618-95d4-e87940784770

import Definitions.hex_7d.hex_98.Def_rsg_recognition_core

open RSGRecognition

namespace P2M_26d57402

variable {V : Type} {G : SimpleGraph V}

theorem act_inl (f : GraphAut G) (v : V) : act G f (Sum.inl v) = Sum.inl (f.val v) := rfl

theorem act_inr_val (f : GraphAut G) (e : G.edgeSet) (e' : G.edgeSet)
    (h : act G f (Sum.inr e) = Sum.inr e') : e'.val = Sym2.map f.val e.val := by
  simp only [act, Sum.map_inr, Sum.inr.injEq] at h
  subst h
  simp [SimpleGraph.Iso.mapEdgeSet, SimpleGraph.Hom.mapEdgeSet]

theorem act_one' (b : Index G) : act G 1 b = b := by
  rcases b with v | e
  · rfl
  · simp only [act, Sum.map_inr, Sum.inr.injEq]
    apply Subtype.ext
    simp [SimpleGraph.Iso.mapEdgeSet, SimpleGraph.Hom.mapEdgeSet]

theorem act_mul' (f g : GraphAut G) (b : Index G) :
    act G (f * g) b = act G f (act G g b) := by
  rcases b with v | e
  · rfl
  · simp only [act, Sum.map_inr, Sum.inr.injEq]
    apply Subtype.ext
    simp [SimpleGraph.Iso.mapEdgeSet, SimpleGraph.Hom.mapEdgeSet, Sym2.map_map]

theorem act_inv_act (f : GraphAut G) (b : Index G) : act G f⁻¹ (act G f b) = b := by
  rw [← act_mul', inv_mul_cancel, act_one']

theorem act_act_inv (f : GraphAut G) (b : Index G) : act G f (act G f⁻¹ b) = b := by
  rw [← act_mul', mul_inv_cancel, act_one']

theorem perm_conj_apply (f h : GraphAut G) (x : V) :
    (h * f * h⁻¹).val x = h.val (f.val (h.val.symm x)) := rfl

theorem validAt_conj (a : Index G) (f h : GraphAut G) (hf : ValidAt G a f) :
    ValidAt G (act G h a) (h * f * h⁻¹) := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨?_, ?_, ?_⟩
  · calc h * f * h⁻¹ * (h * f * h⁻¹) = h * (f * f) * h⁻¹ := by simp [mul_assoc]
      _ = 1 := by rw [h1, mul_one, mul_inv_cancel]
  · intro hc
    apply h2
    have := congrArg (fun x => h⁻¹ * x * h) hc
    simpa [mul_assoc] using this
  · rcases a with v | e
    · obtain ⟨hv, hw⟩ := h3
      rw [act_inl]
      refine ⟨?_, ?_⟩
      · rw [perm_conj_apply]
        simp [hv]
      · intro w hvw hfix
        rw [perm_conj_apply] at hfix
        apply hw (h.val.symm w)
        · have := (h.property v (h.val.symm w))
          rw [Equiv.apply_symm_apply] at this
          exact this.mp hvw
        · have := congrArg h.val.symm hfix
          simpa using this
    · obtain ⟨e', he'⟩ : ∃ e', act G h (Sum.inr e) = Sum.inr e' := ⟨_, rfl⟩
      rw [he']
      have hval := act_inr_val h e e' he'
      intro u v huv
      have hsym : s(h.val.symm u, h.val.symm v) = e.val := by
        have := congrArg (Sym2.map h.val.symm) huv
        rw [hval, Sym2.map_map, Sym2.map_mk] at this
        simpa using this
      obtain ⟨hu, hv⟩ := h3 _ _ hsym
      refine ⟨?_, ?_⟩
      · rw [perm_conj_apply, hu]; simp
      · rw [perm_conj_apply, hv]; simp


theorem forward (hG : IsRSG G) : HasCentralWitnesses G := by
  obtain ⟨sigma, hvalid, hloos⟩ := hG
  let H : Subgroup (GraphAut G) :=
    { carrier := {h | ∀ b, sigma (act G h b) = h * sigma b * h⁻¹}
      one_mem' := by intro b; simp [act_one']
      mul_mem' := by
        intro x y hx hy b
        simp only [Set.mem_setOf_eq] at hx hy ⊢
        rw [act_mul', hx, hy]; simp [mul_assoc]
      inv_mem' := by
        intro x hx b
        simp only [Set.mem_setOf_eq] at hx ⊢
        have := hx (act G x⁻¹ b)
        rw [act_act_inv] at this
        rw [this]; simp [mul_assoc] }
  have hmem : ∀ a, sigma a ∈ H := by
    intro a b
    have := hloos a b
    calc sigma (act G (sigma a) b) = sigma (act G (sigma a) b) * sigma a * (sigma a)⁻¹ := by simp
      _ = sigma a * sigma b * (sigma a)⁻¹ := by rw [this]
  refine ⟨H, fun a => ⟨⟨sigma a, hmem a⟩, hvalid a, ?_⟩⟩
  intro h hh
  apply Subtype.ext
  have hh2 : ∀ b, sigma (act G h.val b) = h.val * sigma b * h.val⁻¹ := h.property
  have := hh2 a
  rw [hh] at this
  show sigma a * h.val = h.val * sigma a
  calc sigma a * h.val = (h.val * sigma a * h.val⁻¹) * h.val := by rw [← this]
    _ = h.val * sigma a := by simp

def orbSetoid (H : Subgroup (GraphAut G)) : Setoid (Index G) where
  r a b := ∃ h : H, act G h.val a = b
  iseqv := {
    refl := fun a => ⟨1, act_one' a⟩
    symm := fun {a b} ⟨h, hh⟩ => ⟨h⁻¹, by rw [← hh]; exact act_inv_act h.val a⟩
    trans := fun {a b c} ⟨h1, hh1⟩ ⟨h2, hh2⟩ =>
      ⟨h2 * h1, by rw [Subgroup.coe_mul, act_mul', hh1, hh2]⟩ }

theorem backward (hG : HasCentralWitnesses G) : IsRSG G := by
  obtain ⟨H, hw⟩ := hG
  choose F hFvalid hFcomm using hw
  let S := orbSetoid H
  let rep : Index G → Index G := fun b => (Quotient.mk S b).out
  have hrep : ∀ b, ∃ h : H, act G h.val (rep b) = b := fun b => Quotient.mk_out (s := S) b
  choose hb hhb using hrep
  let sigmaH : Index G → H := fun b => hb b * F (rep b) * (hb b)⁻¹
  have hwd : ∀ b (k : H), act G k.val (rep b) = b → sigmaH b = k * F (rep b) * k⁻¹ := by
    intro b k hk
    have hstab : act G (k⁻¹ * hb b).val (rep b) = rep b := by
      have h0 := act_inv_act k.val (rep b)
      rw [hk] at h0
      rw [Subgroup.coe_mul, act_mul', hhb b]
      exact h0
    have hc := hFcomm (rep b) (k⁻¹ * hb b) hstab
    calc sigmaH b = hb b * F (rep b) * (hb b)⁻¹ := rfl
      _ = k * ((k⁻¹ * hb b) * F (rep b)) * (hb b)⁻¹ := by simp [mul_assoc]
      _ = k * (F (rep b) * (k⁻¹ * hb b)) * (hb b)⁻¹ := by rw [hc]
      _ = k * F (rep b) * k⁻¹ := by simp [mul_assoc]
  have hrep_eq : ∀ b (k : H), rep (act G k.val b) = rep b := by
    intro b k
    show (Quotient.mk S (act G k.val b)).out = (Quotient.mk S b).out
    congr 1
    apply Quotient.sound
    exact ⟨k⁻¹, act_inv_act k.val b⟩
  have hequiv : ∀ b (k : H), sigmaH (act G k.val b) = k * sigmaH b * k⁻¹ := by
    intro b k
    have h1 : act G (k * hb b).val (rep (act G k.val b)) = act G k.val b := by
      rw [hrep_eq, Subgroup.coe_mul, act_mul', hhb b]
    rw [hwd _ _ h1, hrep_eq]
    show k * hb b * F (rep b) * (k * hb b)⁻¹ = k * (hb b * F (rep b) * (hb b)⁻¹) * k⁻¹
    simp [mul_assoc, mul_inv_rev]
  refine ⟨fun b => (sigmaH b).val, ?_, ?_⟩
  · intro b
    have := validAt_conj (rep b) (F (rep b)).val (hb b).val (hFvalid (rep b))
    rw [hhb b] at this
    exact this
  · intro a b
    show (sigmaH (act G (sigmaH a).val b)).val * (sigmaH a).val =
      (sigmaH a).val * (sigmaH b).val
    rw [hequiv b (sigmaH a)]
    simp [mul_assoc]

end P2M_26d57402

open RSGRecognition in
theorem solution {V : Type} [Finite V] (G : SimpleGraph V) :
    IsRSG G ↔ HasCentralWitnesses G :=
  ⟨P2M_26d57402.forward, P2M_26d57402.backward⟩

