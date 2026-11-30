-- Prove2me | solution 1 for BinaryCoefficientSpace.vanishing_iff_bounded_certificate
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:24:20.746134+00:00
-- url     : https://prove2.me/submissions/ab640447-ac2d-4ac7-b392-bc1f4f0601e0

import Definitions.hex_1a.hex_c7.Def_B66P0616

open BinaryCoefficientSpace

private theorem cancel (k : Nat) (v w : V k) : plus k v (plus k v w) = w := by
  induction k with
  | zero => rfl
  | succ k ih => obtain ⟨a,x⟩ := v; obtain ⟨b,y⟩ := w; cases a <;> cases b <;> simp [plus, ih] <;> rfl

private theorem pzero (k : Nat) : parity k (zero k) = false := by
  induction k with | zero => rfl | succ k ih => simpa [parity,zero] using ih
private theorem psum (k : Nat) (v w : V k) : parity k (plus k v w) = (parity k v ^^ parity k w) := by
  induction k with
  | zero => rfl
  | succ k ih => obtain ⟨a,x⟩ := v; obtain ⟨b,y⟩ := w; simp only [plus,parity,ih]; cases a <;> cases b <;> cases parity k x <;> cases parity k y <;> rfl
private theorem dzero (k : Nat) (d : V k) : diag k d (zero k) = zero k := by
  induction k with
  | zero => rfl
  | succ k ih => obtain ⟨a,x⟩ := d; cases a <;> simp [diag,zero,ih] <;> rfl
private theorem dsum (k : Nat) (d v w : V k) :
    diag k d (plus k v w) = plus k (diag k d v) (diag k d w) := by
  induction k with
  | zero => rfl
  | succ k ih => obtain ⟨a,t⟩ := d; obtain ⟨b,x⟩ := v; obtain ⟨c,y⟩ := w
                 cases a <;> cases b <;> cases c <;> simp [plus,diag,ih] <;> rfl

private theorem closed (k : Nat) (ds : List (List (V k))) :
    vanish k ds (zero k) ∧ ∀ u v, vanish k ds u → vanish k ds v → vanish k ds (plus k u v) := by
  induction ds with
  | nil => exact ⟨pzero k, fun u v hu hv => by change parity k (plus k u v) = false; rw [psum,hu,hv]; rfl⟩
  | cons d ds ih => exact ⟨fun e _ => by rw [dzero]; exact ih.1, fun u v hu hv e he => by
                               rw [dsum]; exact ih.2 _ _ (hu e he) (hv e he)⟩

private theorem kept (k : Nat) (S : V k → Prop) (hz : S (zero k))
    (ha : ∀ x y, S x → S y → S (plus k x y)) (vs : List (V k)) (cs : List Bool)
    (hv : ∀ x ∈ vs, S x) : S (combine k vs cs) := by
  induction vs generalizing cs with
  | nil => exact hz
  | cons x xs ih => cases cs with
    | nil => exact hz
    | cons t ts => have hrest := ih ts (fun y hy => hv y (.tail x hy)); cases t
                   · exact hrest
                   · exact ha _ _ (hv x (.head _)) hrest

private theorem liftcomb (k : Nat) (vs : List (V k)) (cs : List Bool) :
    combine (k+1) (vs.map (fun x => (false,x))) cs = (false,combine k vs cs) := by
  induction vs generalizing cs with
  | nil => rfl
  | cons x xs ih => cases cs with
    | nil => rfl
    | cons t ts => cases t
                   · exact ih ts
                   · change plus (k+1) (false,x) (combine (k+1) _ ts) = (false,plus k x (combine k xs ts)); rw [ih]; rfl

private theorem frame (k : Nat) (S : V k → Prop) (hz : S (zero k))
    (ha : ∀ x y, S x → S y → S (plus k x y)) :
    ∃ f : Frame k, (∀ v ∈ columns k f, S v) ∧ ∀ x, S x → inside k f x := by
  induction k with
  | zero => exact ⟨(), by simp [columns], fun x _ => ⟨[],rfl,by cases x; rfl⟩⟩
  | succ k ih =>
    obtain ⟨g,hg,reps⟩ := ih (fun y => S (false,y)) hz (fun u v => ha (false,u) (false,v))
    have subcol (p : V (k+1)) (hp : S p) : ∀ v ∈ columns (k+1) (p,g), S v := by
      intro v hv; rcases List.mem_cons.mp hv with h | h
      · exact h ▸ hp
      · obtain ⟨y,hy,eq⟩ := List.mem_map.mp h; exact eq ▸ hg y hy
    have embed (p : V (k+1)) (u : V k) (hu : S (false,u)) : inside (k+1) (p,g) (false,u) := by
      obtain ⟨cs,hl,he⟩ := reps u hu
      exact ⟨false::cs,by simp [hl],by change combine (k+1) _ cs = (false,u); rw [liftcomb,he]⟩
    by_cases H : ∃ t : V k, S (true,t)
    · obtain ⟨t,ht⟩ := H
      refine ⟨((true,t),g),subcol _ ht,?_⟩
      rintro ⟨b,u⟩ hu; cases b
      · exact embed _ _ hu
      · have hrem : S (false,plus k t u) := ha (true,t) (true,u) ht hu
        obtain ⟨cs,hl,he⟩ := reps _ hrem
        refine ⟨true::cs,by simp [hl],?_⟩
        change plus (k+1) (true,t) (combine (k+1) _ cs) = (true,u)
        rw [liftcomb,he]; simp [plus,cancel] <;> rfl
    · refine ⟨(zero (k+1),g),subcol _ hz,?_⟩
      rintro ⟨b,u⟩ hu; cases b
      · exact embed _ _ hu
      · exact (H ⟨u,hu⟩).elim

private theorem sound (k : Nat) (ds : List (List (V k))) (f : Frame k) (hc : tailCertificate k f ds) :
    ∀ x, inside k f x → vanish k ds x := by
  induction ds generalizing f with
  | nil => rintro _ ⟨cs,_,rfl⟩; exact kept k _ (closed k []).1 (closed k []).2 _ cs hc
  | cons d ds ih =>
    obtain ⟨g,hd,ht⟩ := hc
    rintro _ ⟨cs,_,rfl⟩
    apply kept k _ (closed k (d::ds)).1 (closed k (d::ds)).2 _ cs
    intro v hv e he; exact ih g ht _ (hd e he v hv)

private theorem complete (k : Nat) (ds : List (List (V k))) :
    ∃ f : Frame k, (∀ x, vanish k ds x → inside k f x) ∧ tailCertificate k f ds := by
  induction ds with
  | nil =>
    obtain ⟨f,hcol,hrep⟩ := frame k (vanish k []) (closed k []).1 (closed k []).2
    exact ⟨f,hrep,hcol⟩
  | cons d ds ih =>
    obtain ⟨f,hcol,hrep⟩ := frame k (vanish k (d::ds)) (closed k (d::ds)).1 (closed k (d::ds)).2
    obtain ⟨g,rg,tg⟩ := ih
    exact ⟨f,hrep,g,fun e he x hx => rg _ (hcol x hx e he),tg⟩

theorem solution (k : Nat) (ds : List (List (BinaryCoefficientSpace.V k))) (x : BinaryCoefficientSpace.V k) :
    BinaryCoefficientSpace.vanish k ds x ↔ BinaryCoefficientSpace.certified k ds x := by
  constructor
  · intro h; obtain ⟨f,rep,cert⟩ := complete k ds; exact ⟨f,rep x h,cert⟩
  · rintro ⟨f,rep,cert⟩; exact sound k ds f cert x rep
