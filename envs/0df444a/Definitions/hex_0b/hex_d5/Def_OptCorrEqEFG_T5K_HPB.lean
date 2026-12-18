-- Prove2me | Definitions.hex_0b.hex_d5.Def_OptCorrEqEFG_T5K_HPB
-- name    : OptCorrEqEFG_T5K_HPB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T05:28:34.29413+00:00
-- url     : https://prove2.me/theorems/0bd5fb65-6b48-50f8-a9b2-cdceae29aebc
-- title:
--   Theorem 5 proof library: hardness writer I
-- statement:
--   Proof library for Theorem 5 of the mission (FIXP-completeness of computing a behavioral Nash equilibrium of an extensive-form game). This unit is one link of a chain of definition units that together hold the formal proof; it contains polynomial-time encodings of monomials, monomial games and gadgets, and the writer of the game's code.
-- source:
--   Cheval, Horn, Paul, Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Section 6.2 and Appendix H (Theorem 5, p. 54); hardness after Etessami-Yannakakis 2010, Theorem 18

import Definitions.hex_88.hex_d7.Def_OptCorrEqEFG_T5K_HPA
import Definitions.hex_c2.hex_c1.Def_OptCorrEqEFG_T5K_HIF
section PK_Sol5_HPOLY_Enc
set_option autoImplicit false
namespace OptCorrEqEFG.T5H.HP
open FixpReciprocal Turing.MultiTapeTM ComputableTidilyInPolyTime
abbrev Bits := List Bool
abbrev encQ := Encoding.encRat
variable {γ : Type} {input : γ ↪ List Bool}
@[fun_prop] theorem uadd {a b : γ → ℕ} (ha : ComputableTidilyInPolyTime a input encUnary)
    (hb : ComputableTidilyInPolyTime b input encUnary) :
    ComputableTidilyInPolyTime (fun x => a x + b x) input encUnary := unary_add.comp (ha.prod hb)
@[fun_prop] theorem usub {a b : γ → ℕ} (ha : ComputableTidilyInPolyTime a input encUnary)
    (hb : ComputableTidilyInPolyTime b input encUnary) :
    ComputableTidilyInPolyTime (fun x => a x - b x) input encUnary := unary_sub.comp (ha.prod hb)
@[fun_prop] theorem umul {a b : γ → ℕ} (ha : ComputableTidilyInPolyTime a input encUnary)
    (hb : ComputableTidilyInPolyTime b input encUnary) :
    ComputableTidilyInPolyTime (fun x => a x * b x) input encUnary := unary_mul.comp (ha.prod hb)
@[fun_prop] theorem udiv {a b : γ → ℕ} (ha : ComputableTidilyInPolyTime a input encUnary)
    (hb : ComputableTidilyInPolyTime b input encUnary) :
    ComputableTidilyInPolyTime (fun x => a x / b x) input encUnary := unary_div.comp (ha.prod hb)
@[fun_prop] theorem umod {a b : γ → ℕ} (ha : ComputableTidilyInPolyTime a input encUnary)
    (hb : ComputableTidilyInPolyTime b input encUnary) :
    ComputableTidilyInPolyTime (fun x => a x % b x) input encUnary := unary_mod.comp (ha.prod hb)
@[fun_prop] theorem upow {a : γ → ℕ} (d : ℕ) (ha : ComputableTidilyInPolyTime a input encUnary) :
    ComputableTidilyInPolyTime (fun x => a x ^ d) input encUnary := (unary_pow d).comp ha
@[fun_prop] theorem ult {a b : γ → ℕ} (ha : ComputableTidilyInPolyTime a input encUnary)
    (hb : ComputableTidilyInPolyTime b input encUnary) :
    ComputableTidilyInPolyTime (fun x => decide (a x < b x)) input encBool := unary_lt' ha hb
@[fun_prop] theorem ueq {a b : γ → ℕ} (ha : ComputableTidilyInPolyTime a input encUnary)
    (hb : ComputableTidilyInPolyTime b input encUnary) :
    ComputableTidilyInPolyTime (fun x => decide (a x = b x)) input encBool := decide_eq' ha hb
@[fun_prop] theorem band {a b : γ → Bool} (ha : ComputableTidilyInPolyTime a input encBool)
    (hb : ComputableTidilyInPolyTime b input encBool) :
    ComputableTidilyInPolyTime (fun x => a x && b x) input encBool := bool_and' ha hb
def pw (k : ℕ) : ℕ := min 32 (2 ^ k)
theorem pw_eq {k : ℕ} (hk : k ≤ 5) : pw k = 2 ^ k := by
  unfold pw
  have : 2 ^ k ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) hk
  omega
@[fun_prop] theorem upw {a : γ → ℕ} (ha : ComputableTidilyInPolyTime a input encUnary) :
    ComputableTidilyInPolyTime (fun x => pw (a x)) input encUnary :=
  ComputableInPolyTime.binary_min_unary.tidy.comp ((const 32).prod (binary_two_pow.comp ha))
@[fun_prop] theorem qadd {f g : γ → ℚ} (hf : ComputableTidilyInPolyTime f input encQ)
    (hg : ComputableTidilyInPolyTime g input encQ) :
    ComputableTidilyInPolyTime (fun x => f x + g x) input encQ :=
  (ComputableInPolyTime.rat_add' (ComputableInPolyTime.of_tidy hf) (ComputableInPolyTime.of_tidy hg)).tidy
@[fun_prop] theorem qsub {f g : γ → ℚ} (hf : ComputableTidilyInPolyTime f input encQ)
    (hg : ComputableTidilyInPolyTime g input encQ) :
    ComputableTidilyInPolyTime (fun x => f x - g x) input encQ :=
  (ComputableInPolyTime.rat_sub' (ComputableInPolyTime.of_tidy hf) (ComputableInPolyTime.of_tidy hg)).tidy
@[fun_prop] theorem qmul {f g : γ → ℚ} (hf : ComputableTidilyInPolyTime f input encQ)
    (hg : ComputableTidilyInPolyTime g input encQ) :
    ComputableTidilyInPolyTime (fun x => f x * g x) input encQ :=
  (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.of_tidy hf) (ComputableInPolyTime.of_tidy hg)).tidy
@[fun_prop] theorem qdiv {f g : γ → ℚ} (hf : ComputableTidilyInPolyTime f input encQ)
    (hg : ComputableTidilyInPolyTime g input encQ) :
    ComputableTidilyInPolyTime (fun x => f x / g x) input encQ :=
  (ComputableInPolyTime.rat_div' (ComputableInPolyTime.of_tidy hf) (ComputableInPolyTime.of_tidy hg)).tidy
@[fun_prop] theorem qneg {f : γ → ℚ} (hf : ComputableTidilyInPolyTime f input encQ) :
    ComputableTidilyInPolyTime (fun x => -f x) input encQ :=
  (ComputableInPolyTime.rat_neg' (ComputableInPolyTime.of_tidy hf)).tidy
@[fun_prop] theorem qmax {f g : γ → ℚ} (hf : ComputableTidilyInPolyTime f input encQ)
    (hg : ComputableTidilyInPolyTime g input encQ) :
    ComputableTidilyInPolyTime (fun x => max (f x) (g x)) input encQ :=
  (ComputableInPolyTime.rat_max' (ComputableInPolyTime.of_tidy hf) (ComputableInPolyTime.of_tidy hg)).tidy
@[fun_prop] theorem qnat {f : γ → ℕ} (hf : ComputableTidilyInPolyTime f input encUnary) :
    ComputableTidilyInPolyTime (fun x => ((f x : ℕ) : ℚ)) input encQ :=
  (ComputableInPolyTime.rat_natCast' (ComputableInPolyTime.of_tidy (unary_to_binary.comp hf))).tidy
@[fun_prop] theorem qtwo {f : γ → ℕ} (hf : ComputableTidilyInPolyTime f input encUnary) :
    ComputableTidilyInPolyTime (fun x => (2 : ℚ) ^ f x) input encQ :=
  (ComputableInPolyTime.rat_two_pow' (ComputableInPolyTime.of_tidy hf)).tidy
@[fun_prop] theorem qsum {f : γ → List ℚ} (hf : ComputableTidilyInPolyTime f input (encList encQ)) :
    ComputableTidilyInPolyTime (fun x => (f x).sum) input encQ :=
  (ComputableInPolyTime.rat_sum' (ComputableInPolyTime.of_tidy hf)).tidy
@[fun_prop] theorem qconst (q : ℚ) : ComputableTidilyInPolyTime (fun _ : γ => q) input encQ := const q
theorem lookupT {α : Type} {e : α ↪ List Bool} {l : γ → List α} {v : γ → ℕ}
    (z : α) (hl : ComputableTidilyInPolyTime l input (encList e)) (hv : ComputableTidilyInPolyTime v input encUnary) :
    ComputableTidilyInPolyTime (fun x => (l x).getD (v x) z) input e :=
  (listGetD (encA:=e) (encL:=encList e) z).comp (hl.prod hv)
abbrev encMT := encPair encUnary (encPair encUnary (encPair encQ (encList encUnary)))
def monoT (e : Mono) : ℕ × ℕ × ℚ × List ℕ := (e.owner, e.act, e.coef, e.others)
def encMono : Mono ↪ List Bool := ⟨fun e => encMT (monoT e), fun a b h => by
  have h' := encMT.injective h
  cases a; cases b; simp only [monoT, Prod.mk.injEq] at h'; obtain ⟨rfl, rfl, rfl, rfl⟩ := h'; rfl⟩
abbrev encSpT := encPair encUnary (encList encMono)
def encSpec : MSpec ↪ List Bool := ⟨fun s => encSpT (s.np, s.monos), fun a b h => by
  have h' := encSpT.injective h
  cases a; cases b; simp only [Prod.mk.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; rfl⟩
abbrev encPoly := encList (encPair encQ (encList encUnary))
abbrev encGT := encPair encUnary (encPair encUnary (encPair encPoly encPoly))
def gadT (g : Gadget) : ℕ × ℕ × Poly × Poly := (g.v, g.w, g.A, g.B)
def encGadget : Gadget ↪ List Bool := ⟨fun g => encGT (gadT g), fun a b h => by
  have h' := encGT.injective h
  cases a; cases b; simp only [gadT, Prod.mk.injEq] at h'; obtain ⟨rfl, rfl, rfl, rfl⟩ := h'; rfl⟩
abbrev Code := ℕ × ℚ × ℕ × ℕ
abbrev encCode := encPair encUnary (encPair encQ (encPair encUnary encUnary))
def encOp : AlgOp ↪ List Bool := ⟨fun o => encCode o.code, fun a b h => AlgOp.code_injective (encCode.injective h)⟩
abbrev Row := List ℚ × ℚ
abbrev encRowQ := encPair (encList encQ) encQ
abbrev encBT := encPair encUnary (encPair (encList encRowQ) (encPair (encList encOp) (encList encUnary)))
def bdT (d : BasicData) : ℕ × List Row × List AlgOp × List ℕ := (d.circ.n, d.rows, d.circ.ops, d.circ.out)
def encBD : BasicData ↪ List Bool := ⟨fun d => encBT (bdT d), fun a b h => by
  have h' := encBT.injective h
  obtain ⟨r, ⟨n, o, u⟩⟩ := a; obtain ⟨r', ⟨n', o', u'⟩⟩ := b
  simp only [bdT, Prod.mk.injEq] at h'; obtain ⟨rfl, rfl, rfl, rfl⟩ := h'; rfl⟩
section
variable {e : γ → Mono} (he : ComputableTidilyInPolyTime e input encMono)
include he
theorem pmonoT : ComputableTidilyInPolyTime (fun x => monoT (e x)) input encMT := of_enc_eq he fun _ => rfl
@[fun_prop] theorem pOwner : ComputableTidilyInPolyTime (fun x => (e x).owner) input encUnary := by
  have := pmonoT he; exact (fst _ _).comp this
@[fun_prop] theorem pAct : ComputableTidilyInPolyTime (fun x => (e x).act) input encUnary := by
  have := pmonoT he; exact (fst _ _).comp ((snd _ _).comp this)
@[fun_prop] theorem pCoef : ComputableTidilyInPolyTime (fun x => (e x).coef) input encQ := by
  have := pmonoT he; exact (fst _ _).comp ((snd _ _).comp ((snd _ _).comp this))
@[fun_prop] theorem pOthers : ComputableTidilyInPolyTime (fun x => (e x).others) input (encList encUnary) := by
  have := pmonoT he; exact (snd _ _).comp ((snd _ _).comp ((snd _ _).comp this))
end
@[fun_prop] theorem pMonoMk {o a : γ → ℕ} {c : γ → ℚ} {l : γ → List ℕ}
    (ho : ComputableTidilyInPolyTime o input encUnary) (ha : ComputableTidilyInPolyTime a input encUnary)
    (hc : ComputableTidilyInPolyTime c input encQ) (hl : ComputableTidilyInPolyTime l input (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => (⟨o x, a x, c x, l x⟩ : Mono)) input encMono :=
  of_enc_eq (ho.prod (ha.prod (hc.prod hl))) fun _ => rfl
section
variable {s : γ → MSpec} (hs : ComputableTidilyInPolyTime s input encSpec)
include hs
@[fun_prop] theorem pNp : ComputableTidilyInPolyTime (fun x => (s x).np) input encUnary := by
  have : ComputableTidilyInPolyTime (fun x => ((s x).np, (s x).monos)) input encSpT := of_enc_eq hs fun _ => rfl
  exact (fst _ _).comp this
@[fun_prop] theorem pMonos : ComputableTidilyInPolyTime (fun x => (s x).monos) input (encList encMono) := by
  have : ComputableTidilyInPolyTime (fun x => ((s x).np, (s x).monos)) input encSpT := of_enc_eq hs fun _ => rfl
  exact (snd _ _).comp this
end
@[fun_prop] theorem pSpecMk {n : γ → ℕ} {l : γ → List Mono}
    (hn : ComputableTidilyInPolyTime n input encUnary) (hl : ComputableTidilyInPolyTime l input (encList encMono)) :
    ComputableTidilyInPolyTime (fun x => (⟨n x, l x⟩ : MSpec)) input encSpec :=
  of_enc_eq (hn.prod hl) fun _ => rfl
section
variable {g : γ → Gadget} (hg : ComputableTidilyInPolyTime g input encGadget)
include hg
theorem pgadT : ComputableTidilyInPolyTime (fun x => gadT (g x)) input encGT := of_enc_eq hg fun _ => rfl
@[fun_prop] theorem pGv : ComputableTidilyInPolyTime (fun x => (g x).v) input encUnary := by
  have := pgadT hg; exact (fst _ _).comp this
@[fun_prop] theorem pGw : ComputableTidilyInPolyTime (fun x => (g x).w) input encUnary := by
  have := pgadT hg; exact (fst _ _).comp ((snd _ _).comp this)
@[fun_prop] theorem pGA : ComputableTidilyInPolyTime (fun x => (g x).A) input encPoly := by
  have := pgadT hg; exact (fst _ _).comp ((snd _ _).comp ((snd _ _).comp this))
@[fun_prop] theorem pGB : ComputableTidilyInPolyTime (fun x => (g x).B) input encPoly := by
  have := pgadT hg; exact (snd _ _).comp ((snd _ _).comp ((snd _ _).comp this))
end
@[fun_prop] theorem pGadMk {v w : γ → ℕ} {A B : γ → Poly}
    (hv : ComputableTidilyInPolyTime v input encUnary) (hw : ComputableTidilyInPolyTime w input encUnary)
    (hA : ComputableTidilyInPolyTime A input encPoly) (hB : ComputableTidilyInPolyTime B input encPoly) :
    ComputableTidilyInPolyTime (fun x => (⟨v x, w x, A x, B x⟩ : Gadget)) input encGadget :=
  of_enc_eq (hv.prod (hw.prod (hA.prod hB))) fun _ => rfl
@[fun_prop] theorem pCode {o : γ → AlgOp} (ho : ComputableTidilyInPolyTime o input encOp) :
    ComputableTidilyInPolyTime (fun x => (o x).code) input encCode := of_enc_eq ho fun _ => rfl
section
variable {d : γ → BasicData} (hd : ComputableTidilyInPolyTime d input encBD)
include hd
theorem pbdT : ComputableTidilyInPolyTime (fun x => bdT (d x)) input encBT := of_enc_eq hd fun _ => rfl
@[fun_prop] theorem pN : ComputableTidilyInPolyTime (fun x => (d x).circ.n) input encUnary := by
  have := pbdT hd; exact (fst _ _).comp this
@[fun_prop] theorem pRows : ComputableTidilyInPolyTime (fun x => (d x).rows) input (encList encRowQ) := by
  have := pbdT hd; exact (fst _ _).comp ((snd _ _).comp this)
@[fun_prop] theorem pOps : ComputableTidilyInPolyTime (fun x => (d x).circ.ops) input (encList encOp) := by
  have := pbdT hd; exact (fst _ _).comp ((snd _ _).comp ((snd _ _).comp this))
@[fun_prop] theorem pOut : ComputableTidilyInPolyTime (fun x => (d x).circ.out) input (encList encUnary) := by
  have := pbdT hd; exact (snd _ _).comp ((snd _ _).comp ((snd _ _).comp this))
end
@[fun_prop] theorem pBDMk {n : γ → ℕ} {r : γ → List Row} {o : γ → List AlgOp} {u : γ → List ℕ}
    (hn : ComputableTidilyInPolyTime n input encUnary) (hr : ComputableTidilyInPolyTime r input (encList encRowQ))
    (ho : ComputableTidilyInPolyTime o input (encList encOp)) (hu : ComputableTidilyInPolyTime u input (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => (⟨r x, ⟨n x, o x, u x⟩⟩ : BasicData)) input encBD :=
  of_enc_eq (hn.prod (hr.prod (ho.prod hu))) fun _ => rfl
end OptCorrEqEFG.T5H.HP

end PK_Sol5_HPOLY_Enc

section PK_Sol5_HPOLY_Mono
set_option autoImplicit false
namespace OptCorrEqEFG.T5H.HP
open FixpReciprocal Turing.MultiTapeTM ComputableTidilyInPolyTime
open OptCorrEqEFG.T5H.HPC (nm rat seq word word_app word_nm word_rq word_seq)
def kindW : FlatKind → Bits
  | .leaf u => nm 0 ++ seq rat u
  | .chance => nm 1
  | .player i I => nm 2 ++ nm i ++ nm I
def edgeW : Option (ℕ × (ℚ ⊕ ℕ)) → Bits
  | none => nm 0
  | some (p, .inl q) => nm 1 ++ nm p ++ rat q
  | some (p, .inr a) => nm 2 ++ nm p ++ nm a
theorem word_kind (k : FlatKind) : word (EFGData.encKind k) = kindW k := by
  cases k <;> simp [EFGData.encKind, kindW, word_app, word_nm, word_seq, word_rq]
theorem word_edge (e : Option (ℕ × (ℚ ⊕ ℕ))) : word (EFGData.encEdge e) = edgeW e := by
  rcases e with _ | ⟨p, q | a⟩ <;> simp [EFGData.encEdge, edgeW, word_app, word_nm, word_rq]
def nodeF (nd : FlatKind × Option (ℕ × (ℚ ⊕ ℕ))) : Bits := kindW nd.1 ++ edgeW nd.2
theorem word_data (s : MSpec) : word (EFGData.encData (monoData s)) =
    nm s.np ++ seq (seq nm) (List.replicate s.np [2]) ++
      seq nodeF ((FlatKind.chance, none) :: (List.range s.E).flatMap s.subNodes) := by
  have h1 : (fun a : FlatKind × Option (ℕ × (ℚ ⊕ ℕ)) => word (EFGData.encNode a)) = nodeF := by
    funext a; unfold EFGData.encNode nodeF; rw [word_app, word_kind, word_edge]
  unfold EFGData.encData monoData
  simp only [word_app, word_nm, word_seq, h1]
def LM (e : Mono) : ℕ := e.others.length + 1
def subSizeC (e : Mono) : ℕ := pw (LM e + 1) - 1
def baseC (s : MSpec) (j : ℕ) : ℕ := 1 + ((s.locals.take j).map subSizeC).sum
def leafOKC (e : Mono) (b : ℕ) : Bool :=
  decide ((b / pw (LM e - 1)) % 2 = e.act) &&
    (List.range (LM e - 1)).all fun ℓ => decide ((b / pw (LM e - 2 - ℓ)) % 2 = 1)
def leafPayC (s : MSpec) (e : Mono) (b : ℕ) : List ℚ :=
  (List.range s.np).map fun i => if decide (i = e.owner) && leafOKC e b then e.coef else 0
def nodeC (s : MSpec) (j ℓ b : ℕ) : Bits :=
  (if ℓ < LM (s.loc j) then nm 2 ++ nm ((movers (s.loc j)).getD ℓ 0) ++ nm 0
    else nm 0 ++ seq rat (leafPayC s (s.loc j) b)) ++
  (if ℓ = 0 then nm 1 ++ nm 0 ++ rat (1 / (s.E : ℚ))
    else nm 2 ++ nm (baseC s j + pw (ℓ - 1) - 1 + b / 2) ++ nm (b % 2))
def subC (s : MSpec) (j : ℕ) : List Bits :=
  (List.range (LM (s.loc j) + 1)).flatMap fun ℓ => (List.range (pw ℓ)).map fun b => nodeC s j ℓ b
def allC (s : MSpec) : List Bits := (List.range s.E).flatMap (subC s)
def monoBits (s : MSpec) : Bits :=
  nm s.np ++ seq (seq nm) (List.replicate s.np [2]) ++
    (nm ((allC s).length + 1) ++ (nm 1 ++ nm 0) ++ (allC s).flatten)
def Small (s : MSpec) : Prop := ∀ e ∈ s.locals, e.others.length ≤ 3
theorem LM_eq (e : Mono) : (movers e).length = LM e := by simp [movers, LM]
theorem loc_mem (s : MSpec) {j : ℕ} (hj : j < s.E) : s.loc j ∈ s.locals := by
  unfold MSpec.loc; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
theorem baseC_eq (s : MSpec) (hs : Small s) (j : ℕ) : baseC s j = s.base j := by
  unfold baseC MSpec.base; congr 2
  apply List.map_congr_left; intro e he
  have := hs e (List.mem_of_mem_take he)
  unfold subSizeC subSize; rw [LM_eq, pw_eq (by unfold LM; omega)]
theorem leafOKC_eq (e : Mono) (h : e.others.length ≤ 3) (b : ℕ) : leafOKC e b = MSpec.leafOK e b := by
  unfold leafOKC MSpec.leafOK; rw [LM_eq]
  have h4 : LM e ≤ 4 := by unfold LM; omega
  rw [pw_eq (by omega)]
  congr 1; congr 1; funext ℓ; rw [pw_eq (by omega)]
theorem leafPayC_eq (s : MSpec) (e : Mono) (h : e.others.length ≤ 3) (b : ℕ) :
    leafPayC s e b = s.leafPay e b := by
  unfold leafPayC MSpec.leafPay; rw [leafOKC_eq e h]
  apply List.map_congr_left; intro i _
  by_cases h1 : i = e.owner <;> simp [h1]
theorem subC_eq (s : MSpec) (hs : Small s) {j : ℕ} (hj : j < s.E) :
    (s.subNodes j).map nodeF = subC s j := by
  have hb := hs _ (loc_mem s hj)
  unfold MSpec.subNodes subC; dsimp only
  rw [LM_eq, List.map_flatMap]
  apply List.flatMap_congr; intro ℓ hℓ
  have hℓ' : ℓ ≤ LM (s.loc j) := by simpa [Nat.lt_succ_iff] using hℓ
  have h4 : LM (s.loc j) ≤ 4 := by unfold LM; omega
  rw [pw_eq (by omega), List.map_map]
  apply List.map_congr_left; intro b _
  simp only [Function.comp_apply, nodeF, nodeC]
  congr 1
  · split_ifs <;> simp [kindW, leafPayC_eq s _ hb]
  · split_ifs with h0
    · simp [edgeW]
    · simp [edgeW, baseC_eq s hs, pw_eq (show ℓ - 1 ≤ 5 by omega)]
theorem monoBits_eq (s : MSpec) (hs : Small s) : monoBits s = word (EFGData.encData (monoData s)) := by
  rw [word_data]
  have key : ((List.range s.E).flatMap s.subNodes).map nodeF = allC s := by
    unfold allC; rw [List.map_flatMap]
    apply List.flatMap_congr; intro j hj
    exact subC_eq s hs (List.mem_range.mp hj)
  have hlen : ((List.range s.E).flatMap s.subNodes).length = (allC s).length := by
    rw [← key, List.length_map]
  have hr : nodeF (FlatKind.chance, none) = nm 1 ++ nm 0 := rfl
  unfold monoBits
  simp only [HPC.seq, List.length_cons, List.flatMap_cons, List.append_assoc, hr, hlen]
  rw [← key]; rfl
end OptCorrEqEFG.T5H.HP

end PK_Sol5_HPOLY_Mono

section PK_Sol5_HPOLY_MonoPT
set_option autoImplicit false
namespace OptCorrEqEFG.T5H.HP
open FixpReciprocal Turing.MultiTapeTM ComputableTidilyInPolyTime
open OptCorrEqEFG.T5H.HPC (nm rat seq)
attribute [local fun_prop] HPC.pnm HPC.prat HPC.pseq
variable {γ : Type} {input : γ ↪ List Bool}
theorem sum_pt : ComputableTidilyInPolyTime (fun l : List ℕ => l.sum) (encList encUnary) encUnary := by
  have h : ∀ l : List ℕ, l.sum = (l.flatMap fun n => List.replicate n true).length := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => rw [List.sum_cons, List.flatMap_cons, List.length_append, List.length_replicate, ih]
  rw [show (fun l : List ℕ => l.sum) = fun l => (l.flatMap fun n => List.replicate n true).length from funext h]
  have : ComputableTidilyInPolyTime (fun l : List ℕ => l.flatMap fun n => List.replicate n true)
      (encList encUnary) (encList encBool) :=
    flatMapWithInput id' (replicate (snd _ _) (const true))
  exact (length_list _).comp this
@[fun_prop] theorem usum {f : γ → List ℕ} (hf : ComputableTidilyInPolyTime f input (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => (f x).sum) input encUnary := sum_pt.comp hf
@[fun_prop] theorem ulen {α : Type} {e : α ↪ List Bool} {f : γ → List α}
    (hf : ComputableTidilyInPolyTime f input (encList e)) :
    ComputableTidilyInPolyTime (fun x => (f x).length) input encUnary := (length_list e).comp hf
section
variable {e : γ → Mono} (he : ComputableTidilyInPolyTime e input encMono)
include he
@[fun_prop] theorem pLM : ComputableTidilyInPolyTime (fun x => LM (e x)) input encUnary := by
  unfold LM; fun_prop
@[fun_prop] theorem pMovers : ComputableTidilyInPolyTime (fun x => movers (e x)) input (encList encUnary) := by
  unfold movers; fun_prop
@[fun_prop] theorem pSubSizeC : ComputableTidilyInPolyTime (fun x => subSizeC (e x)) input encUnary := by
  unfold subSizeC; fun_prop
@[fun_prop] theorem pLeafOKC {b : γ → ℕ} (hb : ComputableTidilyInPolyTime b input encUnary) :
    ComputableTidilyInPolyTime (fun x => leafOKC (e x) (b x)) input encBool := by
  unfold leafOKC; fun_prop
end
section
variable {s : γ → MSpec} (hs : ComputableTidilyInPolyTime s input encSpec)
include hs
@[fun_prop] theorem pLocals : ComputableTidilyInPolyTime (fun x => (s x).locals) input (encList encMono) := by
  unfold MSpec.locals; fun_prop
@[fun_prop] theorem pE : ComputableTidilyInPolyTime (fun x => (s x).E) input encUnary := by
  unfold MSpec.E; fun_prop
@[fun_prop] theorem pLoc {j : γ → ℕ} (hj : ComputableTidilyInPolyTime j input encUnary) :
    ComputableTidilyInPolyTime (fun x => (s x).loc (j x)) input encMono := by
  unfold MSpec.loc; exact lookupT _ (pLocals hs) hj
@[fun_prop] theorem pBaseC {j : γ → ℕ} (hj : ComputableTidilyInPolyTime j input encUnary) :
    ComputableTidilyInPolyTime (fun x => baseC (s x) (j x)) input encUnary := by
  unfold baseC; fun_prop
@[fun_prop] theorem pLeafPayC {e : γ → Mono} {b : γ → ℕ} (he : ComputableTidilyInPolyTime e input encMono)
    (hb : ComputableTidilyInPolyTime b input encUnary) :
    ComputableTidilyInPolyTime (fun x => leafPayC (s x) (e x) (b x)) input (encList encQ) := by
  unfold leafPayC; fun_prop
@[fun_prop] theorem pNodeC {j l b : γ → ℕ} (hj : ComputableTidilyInPolyTime j input encUnary)
    (hl : ComputableTidilyInPolyTime l input encUnary) (hb : ComputableTidilyInPolyTime b input encUnary) :
    ComputableTidilyInPolyTime (fun x => nodeC (s x) (j x) (l x) (b x)) input encBits := by
  unfold nodeC; fun_prop
@[fun_prop] theorem pSubC {j : γ → ℕ} (hj : ComputableTidilyInPolyTime j input encUnary) :
    ComputableTidilyInPolyTime (fun x => subC (s x) (j x)) input (encList encBits) := by
  unfold subC; fun_prop
@[fun_prop] theorem pAllC : ComputableTidilyInPolyTime (fun x => allC (s x)) input (encList encBits) := by
  unfold allC; fun_prop
@[fun_prop] theorem pMonoBits : ComputableTidilyInPolyTime (fun x => monoBits (s x)) input encBits := by
  unfold monoBits
  have h := bitsFlatten (pAllC hs)
  fun_prop
end
end OptCorrEqEFG.T5H.HP

end PK_Sol5_HPOLY_MonoPT

section PK_Sol5_HPOLY_Params
set_option autoImplicit false
namespace OptCorrEqEFG.T5H.HP
open FixpReciprocal Turing.MultiTapeTM ComputableTidilyInPolyTime
open OptCorrEqEFG.T5H.HPC (nm rat seq word word_app word_nm word_rq word_seq)
attribute [local fun_prop] HPC.pnm HPC.prat HPC.pseq
def rowW (r : List ℚ × ℚ) : Bits := seq rat r.1 ++ rat r.2
def opW (c : Code) : Bits := nm c.1 ++ rat c.2.1 ++ nm c.2.2.1 ++ nm c.2.2.2
def dataW (b : BasicData) : Bits :=
  nm b.circ.n ++ seq rowW b.rows ++ seq (fun o => opW o.code) b.circ.ops ++ seq nm b.circ.out
theorem word_basic (b : BasicData) : word (encBasicData b) = dataW b := by
  have h1 : (fun r => word (encRow r)) = rowW := by
    funext r; unfold encRow rowW; rw [word_app, word_seq, word_rq]; simp only [word_rq]
  have h2 : (fun o => word (encAlgOp o)) = fun o => opW o.code := by
    funext o; unfold encAlgOp opW; rw [word_app, word_app, word_app, word_nm, word_rq, word_nm, word_nm]
  have h3 : (fun n => word (fNat n)) = nm := by funext n; exact word_nm n
  unfold encBasicData dataW
  rw [word_app, word_app, word_app, word_nm, word_seq, word_seq, word_seq, h1, h2, h3]
theorem word_length (s : List OnlineCRS.Combine.Sym) : (word s).length = 2 * s.length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [word, List.flatMap_cons, List.length_append, EFGData.symBits] at ih ⊢
    simp [ih]; ring
theorem Lsz_eq (b : BasicData) : Lsz b = (dataW b).length / 2 + 1 := by
  rw [Lsz, ← word_basic, word_length]; omega
variable {γ : Type} {input : γ ↪ List Bool}
section
variable {d : γ → BasicData} (hd : ComputableTidilyInPolyTime d input encBD)
include hd
@[fun_prop] theorem pDataW : ComputableTidilyInPolyTime (fun x => dataW (d x)) input encBits := by
  unfold dataW rowW opW; fun_prop
@[fun_prop] theorem pLsz : ComputableTidilyInPolyTime (fun x => Lsz (d x)) input encUnary := by
  rw [show (fun x => Lsz (d x)) = fun x => (dataW (d x)).length / 2 + 1 from funext fun x => Lsz_eq _]
  exact uadd (udiv (length_bits_comp (pDataW hd)) (const 2)) (const 1)
@[fun_prop] theorem pnI : ComputableTidilyInPolyTime (fun x => nI (d x)) input encUnary := by
  unfold nI; fun_prop
@[fun_prop] theorem pmR : ComputableTidilyInPolyTime (fun x => mR (d x)) input encUnary := by
  unfold mR; fun_prop
@[fun_prop] theorem pK : ComputableTidilyInPolyTime (fun x => K (d x)) input encUnary := by
  unfold K; fun_prop
@[fun_prop] theorem pbexp : ComputableTidilyInPolyTime (fun x => bexp (d x)) input encUnary := by
  unfold bexp; fun_prop
@[fun_prop] theorem plexp : ComputableTidilyInPolyTime (fun x => lexp (d x)) input encUnary := by
  unfold lexp; fun_prop
@[fun_prop] theorem pBq : ComputableTidilyInPolyTime (fun x => Bq (d x)) input encQ := by
  unfold Bq; fun_prop
@[fun_prop] theorem pLam : ComputableTidilyInPolyTime (fun x => Lam (d x)) input encQ := by
  unfold Lam; fun_prop
@[fun_prop] theorem pRq : ComputableTidilyInPolyTime (fun x => Rq (d x)) input encQ := by
  unfold Rq; fun_prop
@[fun_prop] theorem pkap : ComputableTidilyInPolyTime (fun x => kap (d x)) input encQ := by
  unfold kap; fun_prop
@[fun_prop] theorem pDexp : ComputableTidilyInPolyTime (fun x => Dexp (d x)) input encUnary := by
  unfold Dexp; fun_prop
@[fun_prop] theorem paE {r j : γ → ℕ} (hr : ComputableTidilyInPolyTime r input encUnary)
    (hj : ComputableTidilyInPolyTime j input encUnary) :
    ComputableTidilyInPolyTime (fun x => aE (d x) (r x) (j x)) input encQ := by
  unfold aE; exact lookupT 0 ((fst _ _).comp (lookupT _ (pRows hd) hr)) hj
@[fun_prop] theorem pbE {r : γ → ℕ} (hr : ComputableTidilyInPolyTime r input encUnary) :
    ComputableTidilyInPolyTime (fun x => bE (d x) (r x)) input encQ := by
  unfold bE; exact (snd _ _).comp (lookupT _ (pRows hd) hr)
section lay
variable {j : γ → ℕ} (hj : ComputableTidilyInPolyTime j input encUnary)
include hj
omit hd in
@[fun_prop] theorem pXv : ComputableTidilyInPolyTime (fun x => Xv (j x)) input encUnary := by unfold Xv; exact hj
@[fun_prop] theorem pPv : ComputableTidilyInPolyTime (fun x => Pv (d x) (j x)) input encUnary := by unfold Pv; fun_prop
@[fun_prop] theorem pYv : ComputableTidilyInPolyTime (fun x => Yv (d x) (j x)) input encUnary := by unfold Yv; fun_prop
@[fun_prop] theorem pTv : ComputableTidilyInPolyTime (fun x => Tv (d x) (j x)) input encUnary := by unfold Tv TB; fun_prop
@[fun_prop] theorem pCv : ComputableTidilyInPolyTime (fun x => Cv (d x) (j x)) input encUnary := by unfold Cv TB; fun_prop
@[fun_prop] theorem pnumV : ComputableTidilyInPolyTime (fun x => numV (d x) (j x)) input encUnary := by
  unfold numV OB TB; fun_prop
@[fun_prop] theorem pdenV : ComputableTidilyInPolyTime (fun x => denV (d x) (j x)) input encUnary := by
  unfold denV OB TB; fun_prop
@[fun_prop] theorem pblk : ComputableTidilyInPolyTime (fun x => blk (d x) (j x)) input encUnary := by
  unfold blk CB OB TB; fun_prop
@[fun_prop] theorem pNp' : ComputableTidilyInPolyTime (fun x => Np (d x) (j x)) input encUnary := by unfold Np; fun_prop
@[fun_prop] theorem pNn : ComputableTidilyInPolyTime (fun x => Nn (d x) (j x)) input encUnary := by unfold Nn; fun_prop
@[fun_prop] theorem pMp : ComputableTidilyInPolyTime (fun x => Mp (d x) (j x)) input encUnary := by unfold Mp; fun_prop
@[fun_prop] theorem pMn : ComputableTidilyInPolyTime (fun x => Mn (d x) (j x)) input encUnary := by unfold Mn; fun_prop
end lay
@[fun_prop] theorem ptw : ComputableTidilyInPolyTime (fun x => tw (d x)) input encUnary := by
  unfold tw; fun_prop
@[fun_prop] theorem pnpl : ComputableTidilyInPolyTime (fun x => npl (d x)) input encUnary := by
  unfold npl CB OB TB; fun_prop
end
end OptCorrEqEFG.T5H.HP

end PK_Sol5_HPOLY_Params


