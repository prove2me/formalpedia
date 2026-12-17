-- Prove2me | solution 1 for OptCorrEqEFG.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:35:44.446453+00:00
-- url     : https://prove2.me/submissions/8e6d584f-30d9-410e-a355-6374d52027cf

import Definitions.hex_df.hex_fb.Def_OptCorrEqEFG_QBFGame
open OptCorrEqEFG OptCorrEqEFG.EFG OptCorrEqEFG.DNFQBF Classical

noncomputable section
namespace GadgetPlay
variable (Φ : DNFQBF)

private abbrev eta : Φ.Player := ⟨0,by omega⟩
private abbrev form : Φ.Player := ⟨1,by omega⟩
private abbrev obj : Φ.Player := ⟨2,by omega⟩
private theorem eta_eq : (0 : Φ.Player) = eta Φ := by apply Fin.ext; simp [eta]
private theorem form_eq : (1 : Φ.Player) = form Φ := by apply Fin.ext; simp [form,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < Φ.numUniv+3)]

private theorem rank_lt {i j : Fin Φ.n} (hi : Φ.univ i = true) (hlt : i < j) :
    Φ.univRank i < Φ.univRank j := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset ?_).2
  · exact ⟨i, by simp [hi,hlt], by simp⟩
  · intro k hk; simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hk ⊢
    exact ⟨hk.1,hk.2.trans hlt⟩
private theorem player_inj {i j : Fin Φ.n} (hi : Φ.univ i = true) (hj : Φ.univ j = true)
    (he : Φ.forallPlayer i hi = Φ.forallPlayer j hj) : i = j := by
  have := congrArg Fin.val he
  simp only [forallPlayer,Nat.add_right_inj] at this
  rcases lt_trichotomy i j with h|h|h
  · exact ((rank_lt Φ hi h).ne this).elim
  · exact h
  · exact ((rank_lt Φ hj h).ne this.symm).elim
private theorem ua (j : Fin Φ.n) (hj : Φ.univ j = true) :
    Φ.gameActs (Φ.forallPlayer j hj) = List.replicate j.val 2 ++ [3] := by
  have h : ∃ t : Fin Φ.n, ∃ ht : Φ.univ t = true, Φ.forallPlayer t ht = Φ.forallPlayer j hj := ⟨j,hj,rfl⟩
  obtain ⟨hh,hp⟩ := Classical.choose_spec h
  have eq := player_inj Φ hh hj hp
  have hn0 : (Φ.forallPlayer j hj).val ≠ 0 := by dsimp [forallPlayer];omega
  have hn1 : (Φ.forallPlayer j hj).val ≠ 1 := by dsimp [forallPlayer];omega
  simp only [gameActs,if_neg hn0,if_neg hn1,dif_pos h,eq]

private abbrev varOf (s : Φ.game.Prof) (i : Fin Φ.n) :=
  s (eta Φ) ⟨i.val, by simp [numInfo,game,gameActs,eta]⟩
private def valOf (s : Φ.game.Prof) (i : Fin Φ.n) : Bool := (varOf Φ s i).val = 1
private abbrev termOf (s : Φ.game.Prof) : Fin Φ.m :=
  (s (form Φ) ⟨0,by simp [numInfo,game,gameActs,form]⟩).cast (by simp [numAct,game,gameActs,form])
private theorem etaAct (s : Φ.game.Prof) (i : Fin Φ.n) :
    Φ.game.stratAct (s (eta Φ)) i.val = some (litAct (valOf Φ s i)) := by
  have hi : i.val < Φ.game.numInfo (eta Φ) := by simp [numInfo,game,gameActs,eta]
  have hb := (varOf Φ s i).isLt
  change (varOf Φ s i).val < Φ.game.numAct (eta Φ) i.val at hb
  have h2 : Φ.game.numAct (eta Φ) i.val = 2 := by simp [numAct,game,gameActs,eta,i.isLt]
  have hb2 : (varOf Φ s i).val < 2 := hb.trans_le h2.le
  change (if h : i.val < _ then some ((s (eta Φ) ⟨i.val,h⟩).val) else none) = _
  rw [dif_pos hi]
  change some (varOf Φ s i).val = _
  simp only [litAct,valOf,decide_eq_true_eq]
  split <;> congr 1 <;> omega
private theorem fAct (s : Φ.game.Prof) : Φ.game.stratAct (s (form Φ)) 0 = some (termOf Φ s).val := by
  simp [stratAct,termOf,numInfo,game,gameActs,form];rfl
private abbrev second (g : Φ.Gad) : Φ.Player := match g with
  | ⟨.compat _,_⟩ => form Φ
  | ⟨.know j _,h⟩ => Φ.forallPlayer j h.1
  | ⟨.doubt j,h⟩ => Φ.forallPlayer j h
private abbrev info (g : Φ.Gad) : ℕ := match g.val with
  | .compat _ => 0 | .know _ i => i.val | .doubt j => j.val
private theorem secSpec (g : Φ.Gad) : Φ.secKind g = NodeKind.player (second Φ g) (info Φ g) := by
  rcases g with ⟨g,h⟩; cases g <;> first | rfl | exact congrArg (fun p => NodeKind.player p 0) (form_eq Φ)
private theorem secIdx (g : Φ.Gad) : info Φ g < Φ.game.numInfo (second Φ g) := by
  rcases g with ⟨g,h⟩
  cases g with
  | compat => simp [info,second,numInfo,game,gameActs,form]
  | know j i => have := h.2; simp [info,second,numInfo,game,ua]; omega
  | doubt j => change Φ.univ j = true at h; simp [info,second,numInfo,game,ua]
private theorem secNum (g : Φ.Gad) : Φ.game.numAct (second Φ g) (info Φ g) = Φ.secActs g.val := by
  rcases g with ⟨g,h⟩
  cases g with
  | compat => simp [numAct,second,info,game,gameActs,form,secActs]
  | know j i =>
    have hj : i.val < j.val := h.2
    simp [numAct,second,info,game,ua,secActs,List.getElem?_append,hj]
  | doubt j => change Φ.univ j = true at h; simp [numAct,second,info,game,ua,secActs,List.getElem?_append]
private abbrev act (s : Φ.game.Prof) (g : Φ.Gad) : Fin (Φ.secActs g.val) :=
  (s (second Φ g) ⟨info Φ g,secIdx Φ g⟩).cast (secNum Φ g)
private theorem secondAct (s : Φ.game.Prof) (g : Φ.Gad) :
    Φ.game.stratAct (s (second Φ g)) (info Φ g) = some (act Φ s g).val := by
  simp [stratAct,act,secIdx]

private abbrev leaf (g : Φ.Gad) (b : Bool) (a : Fin (Φ.secActs g.val)) : Φ.Node :=
  .inr (.inr (.inr ⟨g,b,a⟩))
private abbrev root : Φ.Node := .inl ()
private abbrev first (g : Φ.Gad) : Φ.Node := .inr (.inl g)
private abbrev secondNode (g : Φ.Gad) (b : Bool) : Φ.Node := .inr (.inr (.inl (g,b)))

private theorem leafPath (g : Φ.Gad) (b) (a : Fin (Φ.secActs g.val)) :
    Φ.game.path (leaf Φ g b a) =
      [(root Φ,Sum.inl (1 / (Fintype.card Φ.Gad : ℚ))),
       (first Φ g,Sum.inr (litAct b)),(secondNode Φ g b,Sum.inr a.val)] := by
  classical
  let vs : Finset Φ.Node := {root Φ,first Φ g,secondNode Φ g b}
  have h : vs.card = 3 := by simp [vs]
  have bound : 3 ≤ Fintype.card Φ.Node := h ▸ Finset.card_le_univ vs
  obtain ⟨d,hd⟩ : ∃ d, Fintype.card Φ.Node = d+3 := ⟨_,(Nat.sub_add_cancel bound).symm⟩
  rw [path,hd]; change ((Φ.game.pathAux d (root Φ) ++ _) ++ _) ++ _ = _
  cases d <;> rfl
private def part {V : Type} (G : EFG V) (i : Fin G.n) (e : V × (ℚ ⊕ ℕ)) : Option (ℕ × ℕ) :=
  match G.kind e.1,e.2 with
  | .player j I,Sum.inr a => if j = i then some (I,a) else none
  | _,_ => none
private theorem req {V : Type} [Fintype V] [DecidableEq V] (G : EFG V) (s : G.Prof)
    (p : List (V × (ℚ ⊕ ℕ))) :
    (∀ i, G.StratCons (s i) (p.filterMap (part G i))) ↔
    ∀ e ∈ p, match G.kind e.1,e.2 with
       | .player j I,Sum.inr a => G.stratAct (s j) I = some a | _,_ => True := by
  constructor
  · intro h e he
    cases hk : G.kind e.1 <;> cases hl : e.2 <;> try trivial
    rename_i j I a
    exact h j (I,a) (List.mem_filterMap.mpr ⟨e,he,by simp [part,hk,hl]⟩)
  · intro h i q hq
    obtain ⟨e,he,hm⟩ := List.mem_filterMap.mp hq
    have hE := h e he
    cases hk : G.kind e.1 <;> cases hl : e.2 <;> simp only [part,hk,hl] at hm hE <;> try contradiction
    split at hm <;> try contradiction
    next eq => subst i; cases hm; exact hE

private theorem goodLeaf (s : Φ.game.Prof) (g : Φ.Gad) (b) (a : Fin (Φ.secActs g.val)) :
    Φ.game.ProfCons s (leaf Φ g b a) ↔ valOf Φ s (Φ.gadVar g.val) = b ∧ act Φ s g = a := by
  change (∀ i, Φ.game.StratCons (s i) ((Φ.game.path _).filterMap (part Φ.game i))) ↔ _
  rw [req,leafPath]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  have k0 : Φ.game.kind (root Φ) = NodeKind.chance := rfl
  have k1 : Φ.game.kind (first Φ g) = NodeKind.player (0:Φ.Player) (Φ.gadVar g.val).val := rfl
  have k2 : Φ.game.kind (secondNode Φ g b) = NodeKind.player (second Φ g) (info Φ g) := secSpec Φ g
  simp only [k0,k1,k2,true_and,eta_eq,etaAct,secondAct,Option.some.injEq,Fin.ext_iff]
  cases valOf Φ s (Φ.gadVar g.val) <;> cases b <;> simp [litAct]

private theorem leaves_sum (F : Φ.Node → ℝ) : ∑ v ∈ Φ.game.leaves, F v =
    ∑ g : Φ.Gad, ∑ b : Bool, ∑ a : Fin (Φ.secActs g.val), F (leaf Φ g b a) := by
  classical
  simp only [leaves,Finset.sum_filter]
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [IsLeaf,game,Fintype.sum_sigma,Fintype.sum_prod_type,leaf,secSpec]
private theorem chance_leaf (g : Φ.Gad) (b) (a : Fin (Φ.secActs g.val)) :
    Φ.game.chanceProb (leaf Φ g b a) = (Fintype.card Φ.Gad : ℝ)⁻¹ := by
  unfold chanceProb; rw [leafPath]; simp [game]
private def entry (s : Φ.game.Prof) (g : Φ.Gad) (i : Φ.Player) : ℝ :=
  Φ.leafPay g (valOf Φ s (Φ.gadVar g.val)) (act Φ s g).val i
private theorem purePay (s : Φ.game.Prof) (i : Φ.Player) :
    Φ.game.expPay (Φ.game.dirac s) i =
    (Fintype.card Φ.Gad : ℝ)⁻¹ * ∑ g, entry Φ s g i := by
  classical
  unfold expPay
  rw [Finset.sum_eq_single s]
  · rw [leaves_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro g _
    rw [Finset.sum_eq_single (valOf Φ s (Φ.gadVar g.val)),Finset.sum_eq_single (act Φ s g)]
    · rw [chance_leaf]
      have con := (goodLeaf Φ s g _ _).2 ⟨rfl,rfl⟩
      rw [ind,if_pos con]
      have ds : Φ.game.dirac s s = 1 := if_pos rfl
      rw [ds,one_mul,mul_one]
      rfl
    · intro a _ ha;simp [ind,goodLeaf,Ne.symm ha]
    · simp
    · intro b _ hb;simp [ind,goodLeaf,Ne.symm hb]
    · simp
  · intro u _ hu;simp [dirac,hu]
  · simp
private theorem pureObj (s : Φ.game.Prof) :
    Φ.game.expObj (Φ.game.dirac s) Φ.objΦ =
      (Fintype.card Φ.Gad : ℝ)⁻¹ * ∑ g, entry Φ s g (obj Φ) := by
  change (∑ i : Φ.Player, (Φ.objΦ i : ℝ) * Φ.game.expPay (Φ.game.dirac s) i) = _
  rw [Finset.sum_eq_single (obj Φ),purePay]
  · simp [objΦ,obj]
  · intro p _ hp
    have hn : p.val ≠ 2 := fun e => hp (Fin.ext e)
    simp [objΦ,hn]
  · simp
private theorem entry_bin (s : Φ.game.Prof) (g : Φ.Gad) :
    entry Φ s g (obj Φ) = 0 ∨ entry Φ s g (obj Φ) = 1 := by
  rcases g with ⟨g,h⟩
  cases g <;> simp only [entry,leafPay,obj,forallPlayer,Fin.mk.injEq]
  all_goals split_ifs <;> norm_num at * <;> omega

private theorem from_all (s : Φ.game.Prof) (h : ∀ g, entry Φ s g (obj Φ) = 1) :
    ∃ p, Φ.ValidPair p ∧ Φ.IsGoodProfile p s := by
  let θ := valOf Φ s
  let t := termOf Φ s
  have ac (i) : act Φ s ⟨.compat i,trivial⟩ = t := rfl
  refine ⟨(θ,t),?_,?_,?_,?_⟩
  · intro l hl
    rcases l with ⟨i,b⟩
    have hg := h ⟨.compat i,trivial⟩
    have ht := t.isLt
    simp only [entry,leafPay,obj,if_true,gadVar,ac,dif_pos ht] at hg
    by_contra hn
    change ¬ θ i = b at hn
    have hb : b = !(θ i) := by revert hn; cases θ i <;> cases b <;> decide
    rw [hb] at hl
    exact (by simpa [θ,hl] using hg : False)
  · intro i;rw [eta_eq];exact etaAct Φ s i
  · rw [form_eq];exact fAct Φ s
  · intro j hj
    constructor
    · intro i hij
      let g : Φ.Gad := ⟨.know j i,hj,hij⟩
      have hg := h g
      have ha := secondAct Φ s g
      change Φ.game.stratAct (s (Φ.forallPlayer j hj)) i.val = some (act Φ s g).val at ha
      rw [ha]
      have he : (act Φ s g).val = litAct (θ i) := by
        by_contra hn
        change ((if (obj Φ).val = 2 then (if (act Φ s g).val = litAct (θ i) then 1 else 0) else 0 : ℚ) : ℝ) = 1 at hg
        rw [if_pos (show (obj Φ).val = 2 from rfl),if_neg hn] at hg
        norm_num at hg
      exact congrArg some he
    · let g : Φ.Gad := ⟨.doubt j,hj⟩
      have hg := h g
      have ha := secondAct Φ s g
      change Φ.game.stratAct (s (Φ.forallPlayer j hj)) j.val = some (act Φ s g).val at ha
      rw [ha]
      by_contra hn
      have hne : (act Φ s g).val ≠ 2 := fun e => hn (congrArg some e)
      have hno : obj Φ ≠ Φ.forallPlayer j hj := by
        intro he;have := congrArg Fin.val he;dsimp [obj,forallPlayer] at this;omega
      change ((if (act Φ s g).val = 2 then _ else if obj Φ = Φ.forallPlayer j hj then _ else 0 : ℚ) : ℝ) = 1 at hg
      rw [if_neg hne,if_neg hno] at hg
      norm_num at hg

private theorem all_from (s : Φ.game.Prof) (p : (Fin Φ.n → Bool) × Fin Φ.m)
    (hv : Φ.ValidPair p) (hp : Φ.IsGoodProfile p s) (g : Φ.Gad) :
    entry Φ s g (obj Φ) = 1 := by
  have hvv (i) : valOf Φ s i = p.1 i := by
    have h := hp.1 i
    rw [eta_eq,etaAct] at h
    cases e : valOf Φ s i <;> cases f : p.1 i <;> simp_all [litAct]
  have hff : termOf Φ s = p.2 := by
    have h := hp.2.1;rw [form_eq,fAct] at h
    exact Fin.ext (Option.some.inj h)
  rcases g with ⟨g,hg⟩
  cases g with
  | compat i =>
    have hn : (i,!(p.1 i)) ∉ Φ.term p.2 := by
      intro hm
      have h := hv _ hm
      cases e : p.1 i <;> simp [e] at h
    change ((if (obj Φ).val = 2 then (if h : (termOf Φ s).val < Φ.m then
      (if (i, !(valOf Φ s i)) ∈ Φ.term ⟨(termOf Φ s).val,h⟩ then 0 else 1) else 0) else 0 : ℚ) : ℝ) = 1
    simp only [hff,hvv,dif_pos p.2.isLt,if_neg hn,if_pos (show (obj Φ).val = 2 from rfl),Rat.cast_one] <;> norm_num
  | know j i =>
    let g : Φ.Gad := ⟨.know j i,hg⟩
    have h := (hp.2.2 j hg.1).1 i hg.2
    have ha := secondAct Φ s g
    change Φ.game.stratAct (s (Φ.forallPlayer j hg.1)) i.val = some (act Φ s g).val at ha
    rw [ha] at h
    change ((if (obj Φ).val = 2 then (if (act Φ s g).val = litAct (valOf Φ s i) then 1 else 0) else 0 : ℚ) : ℝ) = 1
    rw [if_pos (show (obj Φ).val = 2 from rfl), hvv,if_pos (Option.some.inj h),Rat.cast_one]
  | doubt j =>
    let g : Φ.Gad := ⟨.doubt j,hg⟩
    have h := (hp.2.2 j hg).2
    have ha := secondAct Φ s g
    change Φ.game.stratAct (s (Φ.forallPlayer j hg)) j.val = some (act Φ s g).val at ha
    rw [ha] at h
    change ((if (act Φ s g).val = 2 then (if (obj Φ).val = 2 then 1 else 0) else _ : ℚ) : ℝ) = 1
    rw [if_pos (Option.some.inj h),if_pos (show (obj Φ).val = 2 from rfl),Rat.cast_one] <;> norm_num
end GadgetPlay
open GadgetPlay

theorem solution (Φ : DNFQBF) (hn : 1 ≤ Φ.n) (σ : Φ.game.Prof) :
    ((∃ p, Φ.ValidPair p ∧ Φ.IsGoodProfile p σ) →
        Φ.game.expObj (Φ.game.dirac σ) Φ.objΦ = 1) ∧
    ((¬ ∃ p, Φ.ValidPair p ∧ Φ.IsGoodProfile p σ) →
        Φ.game.expObj (Φ.game.dirac σ) Φ.objΦ < 1) := by
  classical
  letI : Nonempty Φ.Gad := ⟨⟨.compat ⟨0,hn⟩,trivial⟩⟩
  have hc : (0:ℝ) < Fintype.card Φ.Gad := by exact_mod_cast Fintype.card_pos
  rw [pureObj]
  constructor
  · rintro ⟨p,hv,hp⟩
    simp [all_from Φ σ p hv hp, hc.ne']
  · intro hbad
    obtain ⟨g,hg⟩ : ∃ g, entry Φ σ g (obj Φ) ≠ 1 := by
      by_contra! h;exact hbad (from_all Φ σ h)
    have lt : ∑ z, entry Φ σ z (obj Φ) < ∑ _ : Φ.Gad, (1:ℝ) := by
      apply Finset.sum_lt_sum
      · intro z _;rcases entry_bin Φ σ z with h|h <;> simp [h]
      · rcases entry_bin Φ σ g with h|h
        · exact ⟨g,Finset.mem_univ _,by simp [h]⟩
        · contradiction
    rw [inv_mul_lt_iff₀ hc]
    simpa using lt
