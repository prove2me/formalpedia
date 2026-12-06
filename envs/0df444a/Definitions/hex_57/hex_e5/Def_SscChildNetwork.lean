-- Prove2me | Definitions.hex_57.hex_e5.Def_SscChildNetwork
-- name    : SscChildNetwork
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:57:43.355977+00:00
-- url     : https://prove2.me/theorems/57e5254a-310c-5531-8c80-cdce9c17f48c
-- title:
--   Ordered child tensor network and its contraction
-- statement:
--   The child has an edge for every retained port of the group. Its two sides consist of retained vertices and packet vertices, each receiving its own ordered list of argument bits. The parent traverses the weighted sum of these contractions.

import Definitions.hex_72.hex_8b.Def_SscPacketEvaluation

namespace Ssc.D1.TileLayout

variable {K R : Type} [Fintype K] [DecidableEq K] [CommRing R] {n a r l h : ℕ} (L : TileLayout K n a r)

abbrev OldVertices (lv : Fin l → Fin r) (rv : Fin h → Fin r) (g : Fin r) :=
  {v : Fin l // lv v=g} ⊕ {v : Fin h // rv v=g}

/-- Both sides of the parent supply vertices to the retained side of the child. -/
def retainedPorts (lv : Fin l → Fin r) (rv : Fin h → Fin r) (lp : Fin l → List (Fin n)) (rp : Fin h → List (Fin n))
    (lr : ∀ v, ∀ e∈lp v, L.rowSide e=lv v) (rr : ∀ v, ∀ e∈rp v, L.colSide e=rv v) (g : Fin r) :
    OldVertices lv rv g → List (Fin (L.edgeCount g))
  | .inl v => L.rowPortList g (lp v.val) (fun e he => (lr v.val e he).trans v.property)
  | .inr v => L.colPortList g (rp v.val) (fun e he => (rr v.val e he).trans v.property)

def oldEntry (lv : Fin l → Fin r) (rv : Fin h → Fin r) (le : Fin l → List Bool → R) (re : Fin h → List Bool → R) (g : Fin r) :
    OldVertices lv rv g → List Bool → R := Sum.elim (fun v => le v.val) (fun v => re v.val)

/-- Sum over the actual child edge bits. Every retained or packet vertex receives only its ordered list of port bits. -/
noncomputable def childContraction {p : ℕ} (W : Fin n → Fin n → R) (Q : Fin n → L.Addresses → ℕ → R)
    (lv : Fin l → Fin r) (rv : Fin h → Fin r) (lp : Fin l → List (Fin n)) (rp : Fin h → List (Fin n))
    (lr : ∀ v, ∀ e∈lp v, L.rowSide e=lv v) (rr : ∀ v, ∀ e∈rp v, L.colSide e=rv v)
    (le : Fin l → List Bool → R) (re : Fin h → List Bool → R) (g : Fin r) (β : ModeCode (L.counts p) p) : R :=
  ∑ x : Fin (L.edgeCount g) → Bool,
    (∏ v : OldVertices lv rv g, oldEntry lv rv le re g v ((L.retainedPorts lv rv lp rp lr rr g v).map x)) *
    ∏ k : K, L.packetScalar W Q g β k (L.packetCode g k ((L.packetPortList g k).map x))

noncomputable def networkSum (p : ℕ) (W : Fin n → Fin n → R) (Q : Fin n → L.Addresses → ℕ → R)
    (lv : Fin l → Fin r) (rv : Fin h → Fin r) (lp : Fin l → List (Fin n)) (rp : Fin h → List (Fin n))
    (lr : ∀ v, ∀ e∈lp v, L.rowSide e=lv v) (rr : ∀ v, ∀ e∈rp v, L.colSide e=rv v)
    (le : Fin l → List Bool → R) (re : Fin h → List Bool → R) : R :=
  let modes := L.order p
  visitExponents (fun acc xs =>
    let β := readModeWord p modes xs
    acc+(2:R)^(codeWeight (fun g h z => L.tier g h z+1) β)*
      ∏ g, L.childContraction W Q lv rv lp rp lr rr le re g β)
    (List.ofFn (fun i => L.tier (modes i).1 (modes i).2.1 (modes i).2.2)) (p-1) [] 0

end Ssc.D1.TileLayout


