-- Prove2me | solution 1 for TCS500.Atlas.blocked_refutation_clause_count_compression
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T03:44:46.786746+00:00
-- url     : https://prove2.me/submissions/bdfb1986-4f7c-41e6-be69-d980a43af3bf

import Mathlib
import Definitions.hex_64.hex_80.Def_AtlasCNFRefutationChecker

open AtlasA AtlasCNFRefutation

private abbrev L := AtlasCNFRefutation.Lit
private def Weak (G : CNF3) (C : Clause) := ∃ A ∈ G, ∀ a ∈ A, a ∈ C
private def Res (G : CNF3) (C : Clause) (p : L) := ∃ A ∈ G, p ∈ A ∧
    ∃ B ∈ G, opposite p ∈ B ∧ (∀ a ∈ A, a = p ∨ a ∈ C) ∧
    (∀ b ∈ B, b = opposite p ∨ b ∈ C)
private def Block (G : CNF3) (C : Clause) (p : L) := p ∈ C ∧
    ∀ B ∈ G, opposite p ∈ B → ∃ a ∈ C, a.2 ≠ p.2 ∧ opposite a ∈ B
private def Step (G : CNF3) (C : Clause) (i : Nat) :=
  Weak G C ∨ ∃ p : L, p.2 = i ∧ (Res G C p ∨ Block G C p)
private theorem legal_iff (G : CNF3) (C : Clause) : legal G C = true ↔ ∃ i, Step G C i := by
  classical
  simp only [legal,Bool.or_eq_true,weakening,resolution,blocked,List.any_eq_true,
    List.all_eq_true,List.contains_iff_mem,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
    Bool.eq_false_iff,bne_iff_ne, List.contains_iff_mem]
  unfold Step Weak Res Block
  constructor
  · rintro ((w | ⟨A,hA,p,hp,B,hB,⟨hop,ha⟩,hb⟩) | ⟨p,hp,h⟩)
    · exact ⟨0,Or.inl w⟩
    · exact ⟨_,Or.inr ⟨p,rfl,Or.inl ⟨A,hA,hp,B,hB,hop,ha,hb⟩⟩⟩
    · exact ⟨_,Or.inr ⟨p,rfl,Or.inr ⟨hp,fun B hB hmem => (h B hB).resolve_left (not_not_intro (List.contains_iff_mem.mpr hmem))⟩⟩⟩
  · rintro ⟨_,w | ⟨p,rfl,r | ⟨hp,hb⟩⟩⟩
    · exact Or.inl (Or.inl w)
    · obtain ⟨A,hA,hp,B,hB,hop,ha,hb⟩ := r
      exact Or.inl (Or.inr ⟨A,hA,p,hp,B,hB,⟨hop,ha⟩,hb⟩)
    · exact Or.inr ⟨p,hp,fun B hB => or_iff_not_imp_left.mpr (fun h => hb B hB (List.contains_iff_mem.mp (not_not.mp h)))⟩

private def Marked (S : List Nat) (G : CNF3) : CNF3 → Prop
  | [] => [] ∈ G
  | C :: T => (∃ i ∈ S, Step G C i) ∧ Marked S (C :: G) T

private theorem widen {S U : List Nat} (h : S ⊆ U) (G T : CNF3)
    (ok : Marked S G T) : Marked U G T := by
  induction T generalizing G with
  | nil => exact ok
  | cons C T ih =>
    obtain ⟨⟨i,hi,st⟩,rest⟩ := ok
    exact ⟨⟨i,h hi,st⟩, ih _ rest⟩

private theorem mark (G T : CNF3) (h : replay G T = true) :
    ∃ P : List Nat, P.length = T.length ∧ Marked P G T := by
  induction T generalizing G with
  | nil => exact ⟨[],rfl,by simpa [replay,Marked] using h⟩
  | cons C T ih =>
    obtain ⟨hc,ht⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨i,st⟩ := (legal_iff _ _).mp hc
    obtain ⟨P,hlen,rest⟩ := ih _ ht
    exact ⟨i::P,by simp [hlen],⟨⟨i,by simp,st⟩,widen (fun _ h => List.mem_cons_of_mem _ h) _ _ rest⟩⟩

private def Live (S : List Nat) (C : Clause) := ∀ a ∈ C, a.2 ∈ S ∨ a.1 = false
private def ren (f : Nat → Nat) (a : L) : L := (a.1,f a.2)
private theorem op_ren (f : Nat → Nat) (a : L) : ren f (opposite a) = opposite (ren f a) := rfl
private def Image (S : List Nat) (f : Nat → Nat) (C D : Clause) :=
  ∀ b, b ∈ D ↔ ∃ a ∈ C, a.2 ∈ S ∧ ren f a = b
private def DB (S : List Nat) (f : Nat → Nat) (G H : CNF3) :=
  (∀ C ∈ G, Live S C → ∃ D ∈ H, Image S f C D) ∧
  (∀ D ∈ H, ∃ C ∈ G, Live S C ∧ Image S f C D)

private theorem image_mem {S f C D} (h : Image S f C D) {a : L} (ha : a ∈ C)
    (hs : a.2 ∈ S) : ren f a ∈ D := (h _).mpr ⟨a,ha,hs,rfl⟩
private theorem ren_inj {S : List Nat} {f : Nat → Nat}
    (inj : ∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j) {a b : L}
    (ha : a.2 ∈ S) (hb : b.2 ∈ S) (eq : ren f a = ren f b) : a = b :=
  by
    have h : (ren f a).1 = (ren f b).1 := congrArg Prod.fst eq
    exact Prod.ext h (inj _ ha _ hb (congrArg Prod.snd eq))

private theorem project_step {S : List Nat} {f : Nat → Nat} {G H : CNF3} {C D : Clause}
    (inj : ∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j) (db : DB S f G H)
    (lc : Live S C) (im : Image S f C D) {i : Nat} (hi : i ∈ S) (st : Step G C i) :
    legal H D = true := by
  apply (legal_iff _ _).mpr
  refine ⟨f i,?_⟩
  rcases st with ⟨A,hA,sub⟩ | ⟨p,rfl,res | blk⟩
  · obtain ⟨A',inH,ia⟩ := db.1 A hA (fun a ha => lc a (sub a ha))
    left
    exact ⟨A',inH,fun b hb => by
      obtain ⟨a,ha,hs,rfl⟩ := (ia _).mp hb
      exact image_mem im (sub a ha) hs⟩
  · obtain ⟨A,hA,hp,B,hB,hop,sa,sb⟩ := res
    have side {X : Clause} {q : L} (hq : q.2 ∈ S) (sub : ∀ a ∈ X, a = q ∨ a ∈ C) :
        Live S X := by
      intro a ha
      rcases sub a ha with rfl | mem
      · exact Or.inl hq
      · exact lc a mem
    obtain ⟨A',inA,ia⟩ := db.1 A hA (side hi sa)
    obtain ⟨B',inB,ib⟩ := db.1 B hB (side (q := opposite p) hi sb)
    have sub' {X X' : Clause} {q : L} (ix : Image S f X X')
        (sub : ∀ a ∈ X, a = q ∨ a ∈ C) : ∀ b ∈ X', b = ren f q ∨ b ∈ D := by
      intro b hb
      obtain ⟨a,ha,hs,rfl⟩ := (ix _).mp hb
      exact (sub a ha).imp (congrArg (ren f)) (fun h => image_mem im h hs)
    exact Or.inr ⟨ren f p,rfl,Or.inl ⟨A',inA,image_mem ia hp hi,B',inB,
      image_mem ib hop hi,sub' ia sa,sub' ib sb⟩⟩
  · obtain ⟨hp,block⟩ := blk
    refine Or.inr ⟨ren f p,rfl,Or.inr ⟨image_mem im hp hi,?_⟩⟩
    intro B' inB' hop
    obtain ⟨B,hB,lb,ib⟩ := db.2 B' inB'
    obtain ⟨b,hb,hs,eq⟩ := (ib _).mp hop
    have eb : b = opposite p := ren_inj inj hs hi eq
    obtain ⟨a,ha,ne,hoa⟩ := block B hB (eb ▸ hb)
    have ka : a.2 ∈ S := by
      by_contra no
      have off := (lc a ha).resolve_left no
      have on := (lb (opposite a) hoa).resolve_left no
      simp [opposite,off] at on
    exact ⟨ren f a,image_mem im ha ka,fun eq' => ne (inj _ ka _ hi eq'),image_mem ib hoa ka⟩

private def pool (S : List Nat) : Clause := S.map (true,·) ++ S.map (false,·)
private theorem mem_pool (S : List Nat) (a : L) : a ∈ pool S ↔ a.2 ∈ S := by
  obtain ⟨b,i⟩ := a
  cases b <;> simp [pool]
private def proj (S : List Nat) (f : Nat → Nat) (C : Clause) : Clause :=
  ((pool S).filter (fun a => C.contains a)).map (ren f)
private theorem image_proj (S f C) : Image S f C (proj S f C) := by
  intro b
  simp only [proj,List.mem_map,List.mem_filter,mem_pool,List.contains_iff_mem]
  constructor
  · rintro ⟨a,⟨hs,hc⟩,eq⟩; exact ⟨a,hc,hs,eq⟩
  · rintro ⟨a,hc,hs,eq⟩; exact ⟨a,⟨hs,hc⟩,eq⟩
private def small (S : List Nat) (f : Nat → Nat) (C : Clause) :=
  C.length ≤ 2 * S.length ∧ ∀ a ∈ C, ∃ i ∈ S, a.2 = f i
private theorem small_proj (S f C) : small S f (proj S f C) := by
  constructor
  · simpa [proj,pool,two_mul] using List.length_filter_le (fun a => C.contains a) (pool S)
  · intro a ha
    obtain ⟨b,_,hs,rfl⟩ := (image_proj S f C a).mp ha
    exact ⟨_,hs,rfl⟩
private theorem project_trace {S : List Nat} {f : Nat → Nat}
    (inj : ∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j) (G H T : CNF3)
    (db : DB S f G H) (ok : Marked S G T) :
    ∃ U : CNF3, replay H U = true ∧ U.length ≤ T.length ∧ ∀ C ∈ U, small S f C := by
  classical
  induction T generalizing G H with
  | nil =>
    obtain ⟨D,hd,im⟩ := db.1 [] ok (by simp [Live])
    have he : D = [] := List.eq_nil_iff_forall_not_mem.mpr (by
      intro b hb
      obtain ⟨a,ha,_⟩ := (im b).mp hb
      exact List.not_mem_nil ha)
    exact ⟨[],by simpa [replay,he] using hd,by simp,by simp⟩
  | cons C T ih =>
    obtain ⟨⟨i,hi,st⟩,rest⟩ := ok
    by_cases lc : Live S C
    · let D := proj S f C
      have im : Image S f C D := image_proj _ _ _
      have new : DB S f (C::G) (D::H) := by
        constructor
        · intro A hA live
          rcases List.mem_cons.mp hA with rfl | mem
          · exact ⟨D,by simp,im⟩
          · obtain ⟨B,hB,img⟩ := db.1 A mem live
            exact ⟨B,List.mem_cons_of_mem _ hB,img⟩
        · intro B hB
          rcases List.mem_cons.mp hB with rfl | mem
          · exact ⟨C,by simp,lc,im⟩
          · obtain ⟨A,hA,la,img⟩ := db.2 B mem
            exact ⟨A,List.mem_cons_of_mem _ hA,la,img⟩
      obtain ⟨U,hu,hl,hs⟩ := ih _ _ new rest
      exact ⟨D::U,by simp [replay,project_step inj db lc im hi st,hu],
        by simpa using hl,by simpa using And.intro (small_proj S f C) hs⟩
    · have new : DB S f (C::G) H := by
        constructor
        · intro A hA live
          exact db.1 A ((List.mem_cons.mp hA).resolve_left (fun e => lc (e ▸ live))) live
        · intro B hB
          obtain ⟨A,hA,la,img⟩ := db.2 B hB
          exact ⟨A,List.mem_cons_of_mem _ hA,la,img⟩
      obtain ⟨U,hu,hl,hs⟩ := ih _ _ new rest
      exact ⟨U,hu,by simp; omega,hs⟩

private def vars (F : CNF3) := F.flatten.map Prod.snd
private theorem occurs {F : CNF3} {C : Clause} {a : L} (hc : C ∈ F) (ha : a ∈ C) :
    a.2 ∈ vars F := List.mem_map.mpr ⟨_,List.mem_flatten.mpr ⟨_,hc,ha⟩,rfl⟩
private def litBits (a : L) := a.1 :: codeNat a.2
private def clauseBits (C : Clause) := codeNat C.length ++ C.flatMap litBits
private theorem len_code (n : Nat) : (codeNat n).length = 2*n.log2+3 := by
  simp [codeNat,pack,bin]; omega
private theorem len_mem {α β : Type} (enc : α → List β) {l : List α} {a : α} (ha : a ∈ l) :
    (enc a).length ≤ (l.flatMap enc).length := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · have := ih h; omega
private theorem log_input {F : CNF3} {i : Nat} (h : i ∈ vars F) :
    i.log2 ≤ (cnfBytes F).length := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  obtain ⟨C,hC,ha⟩ := List.mem_flatten.mp ha
  have h1 := len_mem litBits ha
  have h2 := len_mem clauseBits hC
  change _ ≤ (codeNat F.length ++ F.flatMap clauseBits).length
  simp only [clauseBits,litBits,List.length_append,List.length_cons,len_code] at *
  omega
private theorem var_len (F : CNF3) : (vars F).length ≤ (cnfBytes F).length := by
  have inner (C : Clause) : C.length ≤ (clauseBits C).length := by
    have h : C.length ≤ (C.flatMap litBits).length := by
      induction C with
      | nil => simp
      | cons a C ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,litBits]; omega
    simp only [clauseBits,List.length_append]; omega
  have outer : F.flatten.length ≤ (F.flatMap clauseBits).length := by
    induction F with
    | nil => simp
    | cons C F ih =>
      simp only [List.flatten_cons,List.flatMap_cons,List.length_append]
      exact Nat.add_le_add (inner C) ih
  change (F.flatten.map Prod.snd).length ≤ (codeNat F.length ++ F.flatMap clauseBits).length
  simp only [List.length_map,List.length_append]; omega

private theorem flat_bound {α β : Type} (xs : List α) (g : α → List β) (k : Nat)
    (h : ∀ a ∈ xs, (g a).length ≤ k) : (xs.flatMap g).length ≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    simpa [Nat.add_comm] using Nat.add_le_add (h a (by simp)) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

private theorem bound_trace (U : CNF3) (k : Nat) (hk : 1 ≤ k) (hu : U.length ≤ k)
    (h : ∀ C ∈ U, C.length ≤ 2*k ∧ ∀ a ∈ C, a.2.log2 ≤ k+1) :
    (cnfBytes U).length ≤ 32*k^3 := by
  have hc (C : Clause) (mem : C ∈ U) : (clauseBits C).length ≤ 4*k+3 + 2*k*(2*k+6) := by
    obtain ⟨width,logs⟩ := h C mem
    have hs := flat_bound C litBits (2*k+6) (fun a ha => by
      simp only [litBits,List.length_cons,len_code]; have := logs a ha; omega)
    have hn := Nat.log2_le_self C.length
    have hprod := Nat.mul_le_mul_right (2*k+6) width
    simp only [clauseBits,List.length_append,len_code]
    omega
  have hs := flat_bound U clauseBits _ hc
  have hm := Nat.mul_le_mul_right (4*k+3 + 2*k*(2*k+6)) hu
  have hn := Nat.log2_le_self U.length
  change (codeNat U.length ++ U.flatMap clauseBits).length ≤ _
  rw [List.length_append,len_code]
  calc
    _ ≤ 2*k+3 + k*(4*k+3 + 2*k*(2*k+6)) := by omega
    _ ≤ _ := by obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk; ring_nf; omega

/-- A trace can be rewritten using no more lines, with cubic total bit length
in the input bit length and the original number of lines. -/
theorem solution (F T : CNF3) (ok : replay F T = true) :
    ∃ U : CNF3, replay F U = true ∧ U.length ≤ T.length ∧
      (cnfBytes U).length ≤ 32 * ((cnfBytes F).length + T.length + 1)^3 := by
  classical
  obtain ⟨P,hP,marked⟩ := mark F T ok
  let S := vars F ++ P
  let n := (cnfBytes F).length
  let k := n + T.length + 1
  let base := 2^(n+1)
  let f (i : Nat) := if i ∈ vars F then i else base + S.idxOf i
  have sizeS : S.length < k := by
    have := var_len F
    simp only [S,List.length_append,k,n,hP]; omega
  have input {i : Nat} (hi : i ∈ vars F) : i < base := by
    apply lt_of_lt_of_le Nat.lt_log2_self
    exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (log_input hi) 1)
  have inj : ∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j := by
    intro i hi j hj eq
    by_cases a : i ∈ vars F <;> by_cases b : j ∈ vars F <;> simp only [f,a,b,if_true,if_false] at eq
    · exact eq
    · have := input a; omega
    · have := input b; omega
    · exact (List.idxOf_inj hi).mp (Nat.add_left_cancel eq)
  have fixed {C : Clause} (hc : C ∈ F) : Live S C ∧ Image S f C C := by
    have keep {a : L} (ha : a ∈ C) : a.2 ∈ S := List.mem_append_left _ (occurs hc ha)
    have iden {a : L} (ha : a ∈ C) : ren f a = a := by simp [ren,f,occurs hc ha]
    refine ⟨fun _ ha => Or.inl (keep ha), fun b => ⟨fun hb => ⟨b,hb,keep hb,iden hb⟩,?_⟩⟩
    rintro ⟨a,ha,_,eq⟩
    rw [iden ha] at eq; exact eq ▸ ha
  have db : DB S f F F :=
    ⟨fun C hc _ => ⟨C,hc,(fixed hc).2⟩,fun C hc => ⟨C,hc,fixed hc⟩⟩
  obtain ⟨U,hu,hl,smallU⟩ := project_trace inj F F T db (widen (fun _ hm => List.mem_append_right _ hm) _ _ marked)
  refine ⟨U,hu,hl,bound_trace U k (by dsimp [k]; omega) (by dsimp [k]; omega) ?_⟩
  intro C hc
  obtain ⟨width,ids⟩ := smallU C hc
  refine ⟨by omega,?_⟩
  intro a ha
  obtain ⟨i,hi,eq⟩ := ids a ha
  rw [eq]
  by_cases old : i ∈ vars F
  · simp only [f,old,if_true]
    have := log_input old
    dsimp [k,n]; omega
  · simp only [f,old,if_false]
    have pow : base ≤ 2^k := Nat.pow_le_pow_right (by decide) (show n+1 ≤ k by dsimp [k]; omega)
    have idx := List.idxOf_lt_length_of_mem hi
    have exp := Nat.lt_two_pow_self (n := k)
    have bound : base + S.idxOf i < 2^(k+1) := by rw [pow_succ]; omega
    have pos : 0 < base := by dsimp [base]; positivity
    exact Nat.le_of_lt ((Nat.log2_lt (by omega)).mpr bound)
