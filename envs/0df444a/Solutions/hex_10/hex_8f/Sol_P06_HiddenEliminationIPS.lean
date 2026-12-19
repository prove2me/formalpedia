-- Prove2me | solution 1 for P06_HiddenEliminationIPS
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T22:21:58.829951+00:00
-- url     : https://prove2.me/submissions/3187aabe-2383-4554-8bae-0fb81d4b728d

import Definitions.hex_c1.hex_14.Def_P06_HiddenEliminationIPSModel

noncomputable section
namespace HiddenIPS
open MvPolynomial
variable {V U D S T : Type} {n m : Nat}

theorem Linear.zeroEval {p : P (U ⊕ T)} (hp : Linear p) : atZero p = 0 := by
  unfold atZero
  induction hp with
  | zero => simp
  | slot j => simp
  | plus _ _ ih ig => rw [map_add,ih,ig,zero_add]
  | times _ _ ih => rw [map_mul,ih,mul_zero]

theorem Linear.translated {f : V → P U} {r : S → P (U ⊕ T)} (hr : ∀ i, Linear (r i))
    {p : P (V ⊕ S)} (hp : Linear p) : Linear (translate f r p) := by
  unfold translate
  induction hp with
  | zero => rw [map_zero]; exact .zero
  | slot j => rw [bind₁_X_right]; exact hr j
  | plus _ _ ih ig => rw [map_add]; exact .plus ih ig
  | times a _ ih =>
    rw [map_mul, bind₁_rename]
    have h := Linear.times (bind₁ f a) ih
    rw [rename_bind₁] at h
    exact h

def Real (v : U → P D) (G : T → P D) (p : P D) :=
  ∃ c : P (U ⊕ T), Linear c ∧ plug v G c = p

variable {v : U → P D} {G : T → P D} {p q : P D}

theorem Real.zero : Real v G 0 := ⟨0,.zero,map_zero _⟩
theorem Real.slot (i : T) : Real v G (G i) := ⟨X (.inr i),.slot i,by simp [plug]⟩

theorem Real.add (h : Real v G p) (g : Real v G q) : Real v G (p+q) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  exact ⟨_,.plus ha hb,map_add _ _ _⟩

theorem Real.mul (a : P U) (h : Real v G p) : Real v G (bind₁ v a * p) := by
  obtain ⟨b,hb,rfl⟩ := h
  exact ⟨_,.times a hb,by unfold plug; rw [map_mul, bind₁_rename]; rfl⟩

theorem Real.ofSpan (F : S → P U) (hg : ∀ i, Real v G (bind₁ v (F i)))
    {a : P U} (ha : a ∈ Ideal.span (Set.range F)) : Real v G (bind₁ v a) := by
  change a ∈ Submodule.span (P U) (Set.range F) at ha
  induction ha using Submodule.span_induction with
  | mem x h => obtain ⟨i,rfl⟩ := h; exact hg i
  | zero => rw [map_zero]; exact .zero
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | smul r x _ hx => rw [smul_eq_mul,map_mul]; exact hx.mul r

theorem Real.fromIdeal (G : T → P D) (hp : p ∈ Ideal.span (Set.range G)) : Real X G p := by
  have h := Real.ofSpan (v:=X) (G:=G) G (fun i => by rw [bind₁_X_left]; exact Real.slot i) hp
  rw [bind₁_X_left] at h
  exact h

theorem plugTranslate (v : U → P D) (G : T → P D) (F : S → P V) (f : V → P U)
    (r : S → P (U ⊕ T)) (hr : ∀ i, plug v G (r i) = bind₁ v (bind₁ f (F i))) (c : P (V ⊕ S)) :
    plug v G (translate f r c) = bind₁ v (bind₁ f (plug X F c)) := by
  unfold plug translate
  rw [bind₁_bind₁, bind₁_bind₁ (Sum.elim X F), bind₁_bind₁ _ v]
  apply congrArg (fun a => bind₁ a c)
  funext i
  cases i with
  | inl i => simp only [Sum.elim_inl, bind₁_X_right, bind₁_rename]; rfl
  | inr i => exact hr i

theorem ofReal (F : S → P V) (G : T → P D) (v : U → P D) (f : V → P U)
    (h : ∀ i, Real v G (bind₁ v (bind₁ f (F i)))) : Pull F G v f := by
  choose r hl he using h
  refine ⟨r,fun j => ⟨hl j,(hl j).zeroEval,he j⟩,?_,fun _ hc => hc.translated hl⟩
  intro c hc
  constructor
  · have hz : ∀ i, plug X (0 : T → P U) (r i) = bind₁ X (bind₁ f ((0 : S → P V) i)) := by
      intro i; simp only [Pi.zero_apply,map_zero]; exact (hl i).zeroEval
    have hzero : plug X (0 : S → P V) c = 0 := hc.1
    change plug X (0 : T → P U) _ = _
    rw [plugTranslate X 0 0 f r hz,hzero,map_zero,map_zero]
  · rw [plugTranslate _ _ _ _ _ he,hc.2,map_one,map_one]

abbrev Res (G : T → P D) := P D ⧸ Ideal.span (Set.range G)
def red (G : T → P D) : P D →+* Res G := Ideal.Quotient.mk _

theorem red_slot (G : T → P D) (i : T) : red G (G i) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr Ideal.mem_span_range_self

theorem red_cancel (G : T → P D) (p : P D) : red G p + red G p = 0 := by
  rw [← map_add,CharTwo.add_self_eq_zero,map_zero]

theorem red_idem (hb : ∀ i : D, red G (bit i) = 0) (p : P D) :
    IsIdempotentElem (red G p) := by
  have hx (i : D) : red G (X i) * red G (X i) = red G (X i) := by
    apply add_right_cancel (b:=red G (X i))
    rw [red_cancel,← map_mul,← map_add]; exact hb i
  change red G p * red G p = red G p
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h : ∀ b : K, b = 0 ∨ b = 1 := by decide
    rcases h a with rfl | rfl <;> simp
  | add p q hp hq =>
    rw [map_add,add_mul,mul_add,mul_add,hp,hq,mul_comm (red G q) (red G p),
      add_assoc,← add_assoc (red G p * red G q),← map_mul,red_cancel,zero_add]
  | mul_X p i hp => rw [map_mul,mul_mul_mul_comm,hp,hx]

theorem red_defect (hb : ∀ i : D, red G (bit i) = 0) (p : P D) : red G (defect p) = 0 := by
  unfold defect
  rw [map_add,map_mul,show red G p * red G p = red G p from red_idem hb p,red_cancel]

theorem absorb {A : Type} [CommMonoid A] {B : Type} [DecidableEq B]
    (s : Finset B) (f : B → A) {b : B} (hb : b ∈ s) (hi : IsIdempotentElem (f b)) :
    f b * (∏ x ∈ s, f x) = ∏ x ∈ s, f x := by
  rw [← s.mul_prod_erase f hb,← mul_assoc,show f b * f b = f b from hi]

theorem dedup {G : T → P (Fin n)} (hb : ∀ i, red G (bit i) = 0) (a : List (Lit n)) :
    red G (body a) = red G (reduced a.toFinset) := by
  induction a with
  | nil => simp [body,reduced]
  | cons l a ih =>
    change red G (lit l * body a) = _
    rw [map_mul,ih,List.toFinset_cons]
    unfold reduced
    by_cases h : l ∈ a.toFinset
    · rw [Finset.insert_eq_of_mem h,map_prod]
      exact absorb _ (fun x => red G (lit x)) h (red_idem hb _)
    · rw [Finset.prod_insert h,map_mul]

theorem taut {G : T → P (Fin n)} (hb : ∀ i, red G (bit i) = 0)
    (s : Finset (Lit n)) (h : ¬ consistent s) : red G (reduced s) = 0 := by
  unfold consistent at h
  push Not at h
  obtain ⟨i,hf,ht⟩ := h
  let f := fun x => red G (lit x)
  have ez : f (i,false) * f (i,true) = 0 := by
    rw [show f (i,false) * f (i,true) = red G (bit i) by
      simp [f,lit,bit,defect]; ring]
    exact hb i
  unfold reduced
  rw [map_prod]
  change (∏ x ∈ s, f x) = 0
  rw [← absorb s f hf (red_idem hb _),← absorb s f ht (red_idem hb _),← mul_assoc,ez,zero_mul]

variable (I : Instance n m)

theorem bodyPair (u : Fin m) (i : Fin (I.posCount u)) (j : Fin (I.negCount u)) :
    body (pairs I u i j) = body (I.pos u i).body * body (I.neg u j).body := by
  simp [body,pairs]

theorem quotBit (i : Fin n) : red (quotient I) (bit i) = 0 :=
  red_slot (quotient I) (.inr (.inr i))

theorem origBit (i : Full n m) : red (original I) (bit i) = 0 :=
  red_slot (original I) (.inr (.inr (.inr (.inr i))))

theorem pairZero (u : Fin m) (i : Fin (I.posCount u)) (j : Fin (I.negCount u)) :
    red (quotient I) (body (I.pos u i).body) * red (quotient I) (body (I.neg u j).body) = 0 := by
  rw [← map_mul,← bodyPair,dedup (quotBit I)]
  by_cases hc : consistent (pairs I u i j).toFinset
  · exact red_slot (quotient I) (.inr (.inl ⟨_,hc,u,i,j,rfl⟩))
  · exact taut (quotBit I) _ hc

theorem positiveZero (u : Fin m) (i : Fin (I.posCount u)) :
    red (quotient I) (body (I.pos u i).body) * red (quotient I) (1+witness I u) = 0 := by
  let a := fun j => body (I.pos u j).body
  have hw : 1+witness I u = ∏ j, (1+a j) := by
    unfold witness
    rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  have hd : a i * (1+a i) = defect (a i) := by unfold defect; ring
  rw [hw,← map_mul,← Finset.univ.mul_prod_erase (fun j => 1+a j) (Finset.mem_univ i),← mul_assoc]
  change red (quotient I) (a i * (1+a i) * _) = 0
  rw [hd,map_mul,red_defect (quotBit I),zero_mul]

theorem negativeZero (u : Fin m) (j : Fin (I.negCount u)) :
    red (quotient I) (body (I.neg u j).body) * red (quotient I) (witness I u) = 0 := by
  let a := fun i => body (I.pos u i).body
  let b := body (I.neg u j).body
  have h (s : Finset (Fin (I.posCount u))) :
      red (quotient I) b * red (quotient I) (∏ i ∈ s, (1+a i)) = red (quotient I) b := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hn ih =>
      have hp : red (quotient I) (a i) * red (quotient I) b = 0 := pairZero I u i j
      rw [Finset.prod_insert hn,map_mul,← mul_assoc,map_add,map_one,mul_add,mul_one,
        mul_comm (red _ b) (red _ (a i)),hp,add_zero,ih]
  unfold witness
  change red (quotient I) b * red (quotient I) (1 + ∏ i, (1+a i)) = 0
  rw [map_add,map_one,mul_add,mul_one,h,red_cancel]

theorem projectEmbed (a : P (Fin n)) : bind₁ (project I) (embed a) = a := by
  rw [embed,bind₁_bind₁]
  have he : (fun i => bind₁ (project I) (vis i)) = (X : Fin n → P (Fin n)) := by
    funext i; simp [project,vis]
  rw [he,bind₁_X_left]; rfl

theorem projectHid (u : Fin m) : bind₁ (project I) (hid u) = witness I u := by
  simp [hid,project]

theorem reverseSlot (i : Original I) :
    red (quotient I) (bind₁ (project I) (original I i)) = 0 := by
  rcases i with i | ⟨u,i⟩ | ⟨u,j⟩ | i | v
  · rw [original,projectEmbed]; exact red_slot (quotient I) (.inl i)
  · rw [original,map_mul,projectEmbed,map_pow,map_add,map_one,projectHid,map_mul,map_pow,
      IsIdempotentElem.pow_succ_eq _ (red_idem (quotBit I) _)]
    exact positiveZero I u i
  · rw [original,map_mul,projectEmbed,map_pow,projectHid,map_mul,map_pow,
      IsIdempotentElem.pow_succ_eq _ (red_idem (quotBit I) _)]
    exact negativeZero I u j
  · let c := I.mixed i
    have hd : hid c.hidden * (1+hid c.hidden) = defect (hid (n:=n) c.hidden) := by
      unfold defect; ring
    rw [original,mixedPoly,hd,map_mul,map_mul]
    have hd' (a : P (Full n m)) : bind₁ (project I) (defect a) = defect (bind₁ (project I) a) := by
      simp [defect]
    rw [map_mul (bind₁ (project I)),hd',map_mul,red_defect (quotBit I),mul_zero,zero_mul]
  · rw [original,bit,defect,map_add,map_mul]
    exact red_defect (quotBit I) _

theorem toQuotient : Pull (original I) (quotient I) X (project I) := by
  apply ofReal
  intro i
  rw [bind₁_X_left]
  exact Real.fromIdeal _ (Ideal.Quotient.eq_zero_iff_mem.mp (reverseSlot I i))

theorem pairOriginal (u : Fin m) (i : Fin (I.posCount u)) (j : Fin (I.negCount u)) :
    red (original I) (embed (body (pairs I u i j))) = 0 := by
  let A := embed (m:=m) (body (I.pos u i).body)
  let B := embed (m:=m) (body (I.neg u j).body)
  have hp := red_slot (original I) (.inr (.inl ⟨u,i⟩))
  have hn := red_slot (original I) (.inr (.inr (.inl ⟨u,j⟩)))
  change red (original I) (A * (1+hid u)^((I.pos u i).extra+1)) = 0 at hp
  change red (original I) (B * hid u ^ ((I.neg u j).extra+1)) = 0 at hn
  rw [map_mul,map_pow,IsIdempotentElem.pow_succ_eq _ (red_idem (origBit I) _)] at hp hn
  have he : embed (m:=m) (body (pairs I u i j)) =
      B * (A * (1+hid u)) + A * (B * hid u) := by
    rw [bodyPair,embed,map_mul]
    change A*B = _
    rw [show B * (A * (1+hid u)) + A * (B * hid u) = A*B + (A*B*hid u + A*B*hid u) by ring,
      CharTwo.add_self_eq_zero,add_zero]
  rw [he,map_add,map_mul,map_mul (red _) A,map_mul (red _) A,map_mul (red _) B]
  change red (original I) B * (red (original I) A * _) + _ = 0
  rw [hp,hn,mul_zero,mul_zero,zero_add]

theorem dedupCorrection (a : List (Lit n)) :
    reduced a.toFinset + body a ∈ Ideal.span (Set.range (bit (V:=Fin n))) := by
  have hb (i : Fin n) : red bit (bit i) = 0 := red_slot bit i
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change red bit _ = 0
  rw [map_add,dedup hb,red_cancel]

theorem toOriginal : Pull (quotient I) (original I) X vis := by
  apply ofReal
  intro i
  rw [bind₁_X_left]
  rcases i with i | ⟨a,_,u,i,j,rfl⟩ | i
  · exact Real.slot (G:=original I) (.inl i)
  · have hp : Real X (original I) (embed (body (pairs I u i j))) :=
      Real.fromIdeal _ (Ideal.Quotient.eq_zero_iff_mem.mp (pairOriginal I u i j))
    have hc : Real X (original I) (embed (reduced (pairs I u i j).toFinset + body (pairs I u i j))) := by
      apply Real.fromIdeal
      have h := dedupCorrection (pairs I u i j)
      generalize reduced (pairs I u i j).toFinset + body (pairs I u i j) = p at h ⊢
      change p ∈ Submodule.span (P (Fin n)) (Set.range bit) at h
      induction h using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a,rfl⟩ := hx
        have he : embed (m:=m) (bit a) = bit (.inl a) := by
          simp [embed,bit,defect,vis]
        rw [he]
        exact Ideal.Quotient.eq_zero_iff_mem.mp (origBit I _)
      | zero => simp [embed]
      | add x y _ _ hx hy => unfold embed at *; rw [map_add]; exact Ideal.add_mem _ hx hy
      | smul x y _ hy => rw [smul_eq_mul,embed,map_mul]; exact Ideal.mul_mem_left _ _ hy
    unfold embed at hc hp
    rw [map_add] at hc
    have ht := hc.add hp
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero] at ht
    exact ht
  · change Real X (original I) (bind₁ vis (bit i))
    have he : bind₁ (vis (m:=m)) (bit i) = bit (.inl i) := by simp [bit,defect,vis]
    rw [he]; exact Real.slot (G:=original I) (.inr (.inr (.inr (.inr (.inl i)))))

theorem visiblePair (hs : Single I) (u : Fin m) (i : Fin (I.posCount u)) (j : Fin (I.negCount u)) :
    Real vis (original I) (embed (body (pairs I u i j))) := by
  have hp := (Real.slot (v:=vis) (G:=original I) (.inr (.inl ⟨u,i⟩))).mul (body (I.neg u j).body)
  have hn := (Real.slot (v:=vis) (G:=original I) (.inr (.inr (.inl ⟨u,j⟩)))).mul (body (I.pos u i).body)
  rw [original,hs.1,pow_one] at hp
  rw [original,hs.2,pow_one] at hn
  have h := hp.add hn
  unfold embed at *
  rw [bodyPair,map_mul]
  generalize bind₁ (vis (m:=m)) (body (I.pos u i).body) = A at h ⊢
  generalize bind₁ (vis (m:=m)) (body (I.neg u j).body) = B at h ⊢
  rw [show B * (A * (1+hid u)) + A * (B * hid u) = A*B + (A*B*hid u + A*B*hid u) by ring,
      CharTwo.add_self_eq_zero,add_zero] at h
  exact h

theorem visibleOnly (hs : Single I) : Pull (quotient I) (original I) vis X := by
  have hb (i : Fin n) : Real vis (original I) (bind₁ vis (bit i)) := by
    have he : bind₁ (vis (m:=m)) (bit i) = bit (.inl i) := by simp [bit,defect,vis]
    rw [he]; exact Real.slot (G:=original I) (.inr (.inr (.inr (.inr (.inl i)))))
  apply ofReal
  intro s
  rw [bind₁_X_left]
  rcases s with i | ⟨a,_,u,i,j,rfl⟩ | i
  · exact Real.slot (G:=original I) (.inl i)
  · have hc := Real.ofSpan bit hb (dedupCorrection (pairs I u i j))
    rw [map_add] at hc
    have ht := hc.add (visiblePair I hs u i j)
    unfold embed at ht
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero] at ht
    exact ht
  · exact hb i

theorem correction (a : List (Lit n)) : Correction a := by
  by_cases h : consistent a.toFinset
  · obtain ⟨c,hl,he⟩ := Real.fromIdeal bit (dedupCorrection a)
    exact ⟨c,hl,hl.zeroEval,fun _ => he,fun hn => (hn h).elim⟩
  · have hb (i : Fin n) : red bit (bit i) = 0 := red_slot bit i
    have hz : red bit (body a) = 0 := (dedup hb a).trans (taut hb _ h)
    obtain ⟨c,hl,he⟩ := Real.fromIdeal bit (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    exact ⟨c,hl,hl.zeroEval,fun hh => (h hh).elim,fun _ => he⟩

theorem Pull.satisfies {F : S → P V} {f : V → P D} (hp : Pull F G X f)
    {a : D → K} (ha : Satisfies G a) : Satisfies F (fun i => aeval a (f i)) := by
  obtain ⟨r,hr,_⟩ := hp
  intro j
  obtain ⟨_,hz,he⟩ := hr j
  rw [bind₁_X_left] at he
  change plug X G (r j) = bind₁ f (F j) at he
  rw [← aeval_bind₁,← he,plug,aeval_bind₁]
  have hv : (fun i => aeval a (Sum.elim X G i)) =
      (fun i => aeval a (Sum.elim X (0 : T → P D) i)) := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => simp [ha i]
  rw [hv,← aeval_bind₁]
  unfold atZero at hz
  rw [hz,map_zero]

theorem extension (a : Fin n → K) : Satisfies (quotient I) a ↔
    ∃ b : Fin m → K, Satisfies (original I) (Sum.elim a b) := by
  constructor
  · intro ha
    refine ⟨fun u => aeval a (witness I u),?_⟩
    have he : (fun i => aeval a (project I i)) =
        Sum.elim a (fun u => aeval a (witness I u)) := by
      funext i; cases i <;> simp [project]
    rw [← he]
    exact (toQuotient I).satisfies ha
  · rintro ⟨b,hb⟩
    simpa [vis] using (toOriginal I).satisfies hb

end HiddenIPS

open HiddenIPS

theorem solution {n m : Nat} (I : Instance n m) : HiddenIPS.Statement I :=
  ⟨toOriginal I,toQuotient I,visibleOnly I,fun _ _ _ => correction _,extension I⟩

#print axioms solution
