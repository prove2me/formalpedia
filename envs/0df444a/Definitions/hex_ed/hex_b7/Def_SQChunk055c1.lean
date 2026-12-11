-- Prove2me | Definitions.hex_ed.hex_b7.Def_SQChunk055c1
-- name    : SQChunk055c1
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T02:17:27.784311+00:00
-- url     : https://prove2.me/theorems/edb7f37e-8fe2-5ce9-882b-d4ef7a3aaa20
-- title:
--   SQChunk055c1
-- statement:
--   SQChunk055c1 is a split continuation chunk in the square-exponent matrix development, following the published chunk 054b. It contains the first three units (Reset.Child.Follow, Restore.Travel, and BatchDescent.Trail.One) of the former chunk 055 development, narrowed to import only the published predecessor and a single Mathlib module. This chunk continues the assembly and restoration constructions for the matrix-exponent argument.
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/055c1/chunk_55c1.lean (gate run176).

import Definitions.hex_0a.hex_54.Def_SQChunk054b
import Mathlib.Data.Fin.Tuple.Basic

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Assembly.Reset.Child.Follow -/

/-! # Addressing the hardware attached to each parent host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Child
open Coloring Packing

abbrev Suffix (d k l : ℕ) :=
  Format.pair (.pair .bit .bit) (.vec l (.pair (.pair .bit .bit) (.pair (.addr (d + 1)) (.addr k))))

abbrev Input (m d k l : ℕ) := Format.pair (Neighborhood.Rows m d) (.vec (m + k) (Suffix d k l))
abbrev Graph (m l : ℕ) :=
  Format.pair (Neighborhood.Rows m l) (.vec m (.pair (.pair .bit .bit) (Group.Flags l)))

def follow {m d : ℕ} (nav : (Neighborhood.Rows m d).obj) (parent : B m) (hop : B (d + 1)) :=
  if h : hop.val < 2 ^ d then nav parent ⟨hop.val, h⟩ else parent

def build (m d k l : ℕ) (r : (Input m d k l).obj) : (Graph (m + k) l).obj :=
  (fun i j =>
    let parent := (Match.rowIndex m k i).1
    let q := ((r.2 i).2 j).2
    (Match.rowIndex m k).symm (follow r.1 parent q.1, q.2),
   fun i => ((r.2 i).1, fun j => ((r.2 i).2 j).1))

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Child
end

section
/-! # Information represented by the graph header after a reset -/

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Child
open Packing Coloring

variable {F T : Type} {x y : Wire} {L : Fringe x y T} {a u m d : ℕ}

structure Describes (full : Bool) (G : HostNet F L a u) (host : G.V ↪ B m)
    (index : G.V → G.V → B d) (g : (Graph m d).obj) : Prop where
  live : ∀ i, (g.2 i).1.1 = true ↔ i ∈ Set.range host
  frozen : ∀ v, (g.2 (host v)).1.2 = true ↔ G.frozen v
  closed : ∀ v j, g.1 (host v) j ∈ Set.range host
  reciprocal : ∀ i j, g.1 i j ≠ i → ∃! l, g.1 (g.1 i j) l = i
  edge : ∀ v z, z ∈ (if full then G.N else G.C) v ↔
    ∃ j, g.1 (host v) j = host z ∧ ((g.2 (host v)).2 j).1 = true
  core : ∀ v z, z ∈ G.C v ↔ ∃ j, g.1 (host v) j = host z ∧ ((g.2 (host v)).2 j).2 = true
  hop : ∀ v z, z ∈ G.C v → g.1 (host v) (index v z) = host z

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Child
end

/-! # Certifying the graph header from the active and vacant columns -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Child
open Packing Coloring
open scoped Classical

variable {F T : Type} {x y : Wire} {L : Fringe x y T} {a u m d : ℕ}
  (full : Bool) (G : HostNet F L a u) (host : G.V ↪ B m)
  (index : G.V → G.V → B d) (g : (Graph m d).obj)
local notation "adj" => (ite (full = true) G.N G.C)

theorem describes_of_columns
    (live : ∀ i, (g.2 i).1.1 = true ↔ i ∈ Set.range host)
    (frozen : ∀ v, (g.2 (host v)).1.2 = true ↔ G.frozen v)
    (idle : ∀ i ∉ Set.range host, ∀ j, g.1 i j = i)
    (used : ∀ v w, w ∈ adj v → g.1 (host v) (index v w) = host w ∧
      (g.2 (host v)).2 (index v w) = (true, decide (w ∈ G.C v)))
    (spare : ∀ v j, (∀ w ∈ adj v, index v w ≠ j) →
      g.1 (host v) j = host v ∧ (g.2 (host v)).2 j = (false, false)) :
    Describes full G host index g := by
  have sym : ∀ v w, w ∈ adj v → v ∈ adj w := by
    cases full
    · exact G.cs
    · exact G.ns
  have sub : ∀ v, G.C v ⊆ adj v := by
    cases full
    · exact fun _ _ h => h
    · exact G.sub
  have split (v j) :
      (∃ w ∈ adj v, index v w = j) ∨ (g.1 (host v) j = host v ∧ (g.2 (host v)).2 j = (false, false)) := by
    by_cases h : ∃ w ∈ adj v, index v w = j
    · exact .inl h
    exact .inr (spare v j (fun w hw he => h ⟨w, hw, he⟩))
  refine ⟨live, frozen, ?_, ?_, ?_, ?_, fun v w hw => (used v w (sub v hw)).1⟩
  · intro v j
    rcases split v j with ⟨w, hw, rfl⟩|⟨he, _⟩
    · exact ⟨w, (used _ _ hw).1.symm⟩
    · exact ⟨v, he.symm⟩
  · intro i j hn
    by_cases hi : i ∈ Set.range host
    swap
    · exact (hn (idle i hi j)).elim
    obtain ⟨v, rfl⟩ := hi
    rcases split v j with ⟨w, hw, rfl⟩|⟨he, _⟩
    swap
    · exact (hn he).elim
    rw [(used v w hw).1] at hn ⊢
    refine ⟨index w v, (used _ _ (sym _ _ hw)).1, fun l hl => ?_⟩
    rcases split w l with ⟨z, hz, rfl⟩|⟨he, _⟩
    · exact congrArg (index w) (host.injective ((used w z hz).1.symm.trans hl))
    · exact (hn (he.symm.trans hl)).elim
  · intro v w
    constructor
    · intro h
      exact ⟨index v w, (used v w h).1, congrArg Prod.fst (used v w h).2⟩
    rintro ⟨j, hj, h⟩
    rcases split v j with ⟨z, hz, rfl⟩|⟨_, he⟩
    · exact host.injective ((used v z hz).1.symm.trans hj) ▸ hz
    · rw [he] at h; cases h
  · intro v w
    constructor
    · intro h
      obtain ⟨he, hf⟩ := used v w (sub v h)
      exact ⟨index v w, he, by simp [hf, h]⟩
    rintro ⟨j, hj, h⟩
    rcases split v j with ⟨z, hz, rfl⟩|⟨_, he⟩
    · have : z = w := host.injective ((used v z hz).1.symm.trans hj)
      subst z
      simpa only [(used _ _ hz).2, decide_eq_true_eq] using h
    · rw [he] at h; cases h

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Child
end

/-! # Encoding the hardware at each reset host by a common suffix -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {Y w : ℕ}

namespace Child

abbrev Part (R : Rotor F Y w) (Δ n : ℕ) := R.Host (Schedule.Address n) (terminalWidth Δ Y)

def code (R : Rotor F Y w) (Δ n : ℕ) : Part R Δ n ↪ B (extra R Δ n) := by
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  have h := Fintype.card_le_of_embedding (intervalCode n)
  rw [Fintype.card_fin, pow_succ] at h
  have ht := Nat.le_pow_clog (by decide : 1 < 2) (resetPositions R Δ)
  rw [Fintype.card_fin, extra, pow_add 2 n]
  refine le_trans ?_ (Nat.mul_le_mul_left _ ht)
  unfold Part Rotor.Host resetPositions
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  rw [mul_assoc, ← mul_add, ← mul_assoc]
  exact Nat.mul_le_mul_right _ h

end Child
namespace Setup

variable {S : Scheme F} {h u a Δ D : ℕ} {B' c : ℝ} [NeZero Y] [NeZero w]
  (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (fits : U.Fits R c)

abbrev parts : (U.graph R fits).V ≃ U.G.V × Child.Part R Δ (h - a) :=
  Schedule.splitHost R a h (terminalWidth Δ Y)

abbrev neighbors (full : Bool) := if full then (U.graph R fits).N else (U.graph R fits).C

def host : (U.graph R fits).V ↪ B (S.m + Child.extra R Δ (h - a)) :=
  (U.parts R fits).toEmbedding.trans ((U.post.host.prodMap (Child.code R Δ (h - a))).trans
    (Match.rowIndex S.m (Child.extra R Δ (h - a))).symm.toEmbedding)

@[simp] theorem host_parts (i : (U.graph R fits).V) :
    Match.rowIndex S.m (Child.extra R Δ (h - a)) (U.host R fits i) =
      (U.post.host (U.parts R fits i).1, Child.code R Δ (h - a) (U.parts R fits i).2) :=
  (Match.rowIndex _ _).apply_symm_apply _

theorem frozen_parts (i : (U.graph R fits).V) :
    (U.graph R fits).frozen i = U.G.frozen (U.parts R fits i).1 := by
  rcases i with a|b <;> rfl

end Setup
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

/-! # Numbering reset neighbors from the previous header -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
open Packing Coloring Finset
open scoped Classical

variable {V W : Type} {C : V → Finset V} {d : ℕ}

def hops (nav : V → B d → V) (v w : V) : Finset (B d) :=
  univ.filter fun i => nav v i = w

def label (nav : V → B d → V) (v w : V) : Option (B d) :=
  if v = w then none else if h : (hops nav v w).Nonempty then some h.choose else none

theorem label_spec (nav : V → B d → V) {v w : V} (h : w = v ∨ ∃ i, nav v i = w) :
    (label nav v w).elim v (nav v) = w := by
  unfold label
  by_cases he : v = w
  · simp [he]
  obtain ⟨i, hi⟩ := h.resolve_left (Ne.symm he)
  have hh : (hops nav v w).Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  rw [if_neg he, dif_pos hh]
  exact (mem_filter.mp hh.choose_spec).2

theorem label_eq {nav : V → B d → V} {nav' : W → B d → W} {v t : V} {w z : W}
    (he : v = t ↔ w = z) (ht : ∀ j, nav v j = t ↔ nav' w j = z) :
    label nav v t = label nav' w z := by
  have hh : hops nav v t = hops nav' w z := by ext i; simp [hops, ht]
  simp only [label, he, hh]

def chart (nav : V → B d → V) (ok : ∀ v w, w ∈ C v → ∃ i, nav v i = w) : Chart C d where
  label := label nav
  self v := by simp [label]
  inj v i hi j hj he := by
    have decode (i : V) (h : i ∈ insert v (C v)) : (label nav v i).elim v (nav v) = i :=
      label_spec nav ((mem_insert.mp h).imp_right (ok v i))
    rw [← decode i hi, he, decode j hj]

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Encodes
open Packing Coloring
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ}
  {D : Template F} {G : HostNet F L D.scheme.h u} {r : D.format.obj} (p : D.Encodes r G)

theorem host_nav (v : G.V) (j : B D.scheme.d) :
    p.post.host (p.post.nav v j) = D.nav r (p.post.host v) j := by
  have hh : ∃ w, p.post.host w = (r.1 (p.post.host v)).1 j := p.closed v j
  rw [Scheme.Posting.nav, dif_pos hh]
  exact hh.choose_spec

def resetChart : History.Reset.Chart G.C D.scheme.d :=
  History.Reset.chart p.post.nav fun v w he => by
    obtain ⟨i, hi, _⟩ := (p.core v w).mp he
    exact ⟨i, p.post.host.injective ((p.host_nav v i).trans hi)⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Encodes
end

/-!
# Summing over repeated neighbor columns

All padding columns have zero demand. Their presence makes a sum
over the whole neighbor fiber independent of which column was chosen
for an unused contact.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Encodes
open Packing Coloring History.Reset Finset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ}
  {D : Template F} {G : HostNet F L D.scheme.h u} {r : D.format.obj} (p : D.Encodes r G)
  (hu : 0 < u) (c : CoreContact G.C)

abbrev columns := hops p.post.nav c.val.1 c.val.2

theorem contact_mem : p.contactCol c ∈ p.columns c := by
  exact mem_filter.mpr ⟨mem_univ _, p.post.host.injective ((p.host_nav _ _).trans (p.nav_contact c))⟩

include hu in
private theorem no_units (j : B D.scheme.d) (hj : j ∈ p.columns c) (hn : j ≠ p.contactCol c)
    (b : Cell D.scheme.h) : p.usedCol c.val.1 b j = ∅ := by
  apply p.unused hu
  rintro ⟨c', he⟩
  obtain ⟨hv, hj'⟩ := Prod.mk.inj he
  have hs : c'.val.1 = c.val.1 := p.post.host.injective hv
  have ht : p.post.nav c'.val.1 (p.contactCol c') = c'.val.2 := (mem_filter.mp (p.contact_mem c')).2
  rw [hs, hj'] at ht
  have eq : c' = c := Subtype.ext (Prod.ext hs (ht.symm.trans (mem_filter.mp hj).2))
  exact hn (hj'.symm.trans (congrArg p.contactCol eq))

include hu in
theorem column_load (b : Cell D.scheme.h) (w : ℝ) :
    (coreDemands G.ix G.edge).amounts w c b =
      (∑ j ∈ p.columns c, (p.usedCol c.val.1 b j).card : ℕ) * w := by
  rw [p.contact_load hu, sum_eq_single_of_mem _ (p.contact_mem c)]
  exact fun j hj hn => by rw [p.no_units hu c j hj hn, card_empty]

include hu in
theorem column_total (w : ℝ) :
    (∑ b, (coreDemands G.ix G.edge).amounts w c b) =
      (∑ j ∈ p.columns c, (D.unitCount r (p.post.host c.val.1) j).val : ℕ) * w := by
  rw [p.amount_total hu, sum_eq_single_of_mem _ (p.contact_mem c)]
  intro j hj hn
  simp only [p.unit_count, p.no_units hu c j hj hn, card_empty, sum_const_zero]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Encodes
end

/-! # Recovering both stubs of a unit from a local posting -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  (U V : Setup S h u a Δ D Y w B')

abbrev tag (v : U.G.V) (x : Cell h) := (U.r (U.post.host v)).2 (U.post.block x)
abbrev pat (v : U.G.V) (x : Cell h) := S.decode (U.tag v x)

theorem stub_link (i : U.G.E) (t : Bool) :
    let v := Scheme.side U.G i t
    let q := Scheme.side U.G i (!t)
    (U.pat v (U.G.ix i)).peer 0 (U.post.stub i t) = some (U.post.index v q, 0, U.post.stub i (!t)) :=
  U.post.link i t

theorem endpoint (v : U.G.V) (x : Cell h) (t : Bool) (i : B S.e)
    (hp : 0 < (U.pat v x).width 0 i) (hd : (U.pat v x).direction 0 i = t)
    (he : ((U.pat v x).peer 0 i).isSome) :
    ∃ f, Scheme.side U.G f t = v ∧ U.G.ix f = x ∧ U.post.stub f t = i := by
  let p := U.post
  let z : S.Span := ((p.host v, p.block x, 0), i)
  have used : (S.peer U.r z).isSome := by simpa [Scheme.peer, Scheme.pattern, z, p, pat, tag] using he
  obtain ⟨q, hq⟩ := p.toSeating.ends.surjective ⟨z, ⟨0, hp⟩⟩
  have hit := congrArg Sigma.fst hq
  have key (i' : U.G.E) (b : Bool) (j : Fin u)
      (hs : (p.toSeating.ends (Scheme.endBit U.G i' b j)).1 = z) :
      ∃ f, Scheme.side U.G f t = v ∧ U.G.ix f = x ∧ U.post.stub f t = i := by
    have hspan := (p.ordered i' b j).1.symm.trans hs
    have hb : b = t := (p.dir i' b).symm.trans ((congrArg (S.direction U.r) hspan).trans hd)
    subst b
    obtain ⟨ha, hi⟩ := Prod.mk.inj hspan
    exact ⟨i', p.host.injective (Prod.mk.inj ha).1, p.block.injective (Prod.mk.inj (Prod.mk.inj ha).2).1, hi⟩
  change (p.toSeating.ends q).1 = z at hit
  rcases q with (i|e)|(i|e)
  · rw [← hit, p.input] at used
    cases used
  · obtain ⟨⟨f, j⟩, rfl⟩ := U.G.units.bits.symm.surjective e
    exact key f false j hit
  · rw [← hit, p.output] at used
    cases used
  · obtain ⟨⟨f, j⟩, rfl⟩ := U.G.units.bits.symm.surjective e
    exact key f true j hit

theorem stub_nav (e : U.G.E) (t : Bool) :
    let x := Scheme.side U.G e t
    let y := Scheme.side U.G e (!t)
    U.post.nav x (U.post.index x y) = y := by
  cases t
  · exact U.post.nav_target U.hu e
  · exact U.post.return_nav U.hu e

theorem transfer {e : U.G.E} {t : Bool} {v : U.G.V} {z : V.G.V}
    (hv : Scheme.side U.G e t = v) (ht : U.tag v (U.G.ix e) = V.tag z (U.G.ix e)) :
    ∃ f : V.G.E, Scheme.side V.G f t = z ∧ U.G.ix e = V.G.ix f ∧
      (∀ b, U.post.stub e b = V.post.stub f b) ∧
      U.post.index v (Scheme.side U.G e (!t)) = V.post.index z (Scheme.side V.G f (!t)) := by
  subst v
  let i := U.post.stub e t
  let x := U.G.ix e
  let v := Scheme.side U.G e t
  have pat : U.pat v x = V.pat z x := congrArg S.decode ht
  have eq := U.stub_link e t
  change (U.pat v x).peer 0 i = some _ at eq
  obtain ⟨f, hf, hx, hi⟩ := V.endpoint z x t i
    (by rw [← pat]; exact U.hu.trans_eq (U.post.length e t).symm)
    (by rw [← pat]; exact U.post.dir e t)
    (by rw [← pat, eq]; rfl)
  have other := V.stub_link f t
  dsimp only at other
  rw [hf, hx, hi, ← pat, eq, Option.some.injEq] at other
  refine ⟨f, hf, hx.symm, ?_, (Prod.mk.inj other).1⟩
  intro b
  by_cases hb : b = t
  · rw [hb]; exact hi.symm
  have : b = !t := by cases b <;> cases t <;> first | rfl | contradiction
  rw [this]
  exact (Prod.mk.inj (Prod.mk.inj other).2).2

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-!
# Common information read from a template header

A graph with very large full degree can omit its noncore edges
when they cannot affect a split at the present height.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  (U V : Setup S h u a Δ D Y w B') (full : Bool)

abbrev adj := if full then U.G.N else U.G.C

structure Reading where
  flags : U.G.V → (Group.Flags S.d).obj
  counts : U.G.V → B S.d → ℕ
  chart : U.chart.label = label U.post.nav
  links : ∀ v z, z ∈ U.adj full v ↔ ∃ j, U.post.nav v j = z ∧ (flags v j).1 = true
  core : ∀ v z, z ∈ U.G.C v ↔ ∃ j, U.post.nav v j = z ∧ (flags v j).2 = true
  weight : ∀ (c : CoreContact U.G.C) x,
    U.amount c x = (∑ j ∈ hops U.post.nav c.val.1 c.val.2, ((U.pat c.val.1 x).uses j).card : ℕ) * ((u : ℝ) / B')
  total : ∀ c : CoreContact U.G.C,
    (∑ x, U.amount c x) = (∑ j ∈ hops U.post.nav c.val.1 c.val.2, counts c.val.1 j : ℕ) * ((u : ℝ) / B')

def reading {T : Template F} (U : Setup T.scheme T.scheme.h u a Δ D Y w B')
    (b : (Format.vec T.scheme.m T.header).obj) (p : T.Encodes (U.r, b) U.G)
    (he : p.post = U.post) (hc : U.chart = p.resetChart) : U.Reading T.full where
  flags v := T.flags (U.r, b) (U.post.host v)
  counts v j := (T.unitCount (U.r, b) (U.post.host v) j).val
  chart := by rw [hc, ← he]; rfl
  links v z := by
    change z ∈ T.adj U.G v ↔ _
    rw [p.edge, ← he]
    apply exists_congr
    intro j
    rw [← p.host_nav, p.post.host.injective.eq_iff]
  core v z := by
    rw [p.core, ← he]
    apply exists_congr
    intro j
    rw [← p.host_nav, p.post.host.injective.eq_iff]
  weight c x := by
    simp only [pat, tag, ← he, p.block]
    exact p.column_load U.hu c x _
  total c := by
    rw [← he]
    exact p.column_total U.hu c _

variable {U V full} (P : U.Reading full) (Q : V.Reading full)
  (σ : Cell a) (R : Relation U V) (n : ℕ)

structure Look : Prop where
  widen : ∀ {k j v z}, k ≤ j → R k v z → R j v z
  same : ∀ {v z v' z'}, R n v z → R n v' z' → (v = v' ↔ z = z')
  next : ∀ {k v z}, R k v z → ∀ j, R (k + 1) (U.post.nav v j) (V.post.nav z j)
  margin : U.g = V.g
  mix : U.Z.π = V.Z.π
  flags : ∀ {v z}, R n v z → P.flags v = Q.flags z
  counts : ∀ {v z}, R n v z → P.counts v = Q.counts z
  base : ∀ {v z}, R n v z → U.Z.base v = V.Z.base z
  tag : ∀ {v z}, R n v z → ∀ j, U.Z.group j = σ → U.tag v j = V.tag z j
  load : ∀ {v z}, R n v z → ∀ j, U.Z.group j = σ → U.G.load v j = V.G.load z j

namespace Look
variable {P Q σ R n} (p : Look P Q σ R n)
  {v v' : U.G.V} {z z' : V.G.V} {k : ℕ}
include p

theorem group (x : Cell h) : U.Z.group x = V.Z.group x := by unfold Schedule.group; rw [p.mix]

theorem symm : Look Q P σ (flip R) n :=
  ⟨fun h r => p.widen h r, fun r s => (p.same r s).symm, fun r j => p.next r j,
   p.margin.symm, p.mix.symm, fun r => (p.flags r).symm, fun r => (p.counts r).symm,
   fun r => (p.base r).symm, fun r x h => (p.tag r x ((p.group x).trans h)).symm,
   fun r x h => (p.load r x ((p.group x).trans h)).symm⟩

variable (hk : k < n) (hr : R k v z) (ht : R n v' z')
include hk hr ht

theorem reach (j : B S.d) : U.post.nav v j = v' ↔ V.post.nav z j = z' :=
  p.same (p.widen hk (p.next hr j)) ht

theorem labels : U.chart.label v v' = V.chart.label z z' := by
  rw [P.chart, Q.chart]
  exact label_eq (p.same (p.widen hk.le hr) ht) (p.reach hk hr ht)

theorem columns : hops U.post.nav v v' = hops V.post.nav z z' := by
  ext j
  simp only [hops, mem_filter, mem_univ, true_and, p.reach hk hr ht]

theorem links : v' ∈ U.adj full v ↔ z' ∈ V.adj full z := by
  simp only [P.links, Q.links, p.reach hk hr ht, p.flags (p.widen hk.le hr)]

theorem core : v' ∈ U.G.C v ↔ z' ∈ V.G.C z := by
  simp only [P.core, Q.core, p.reach hk hr ht, p.flags (p.widen hk.le hr)]

end Look
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # From matching records to a matching reset region -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup.Look
open Packing Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w k n : ℕ} {B' : ℝ}
  {U V : Setup S h u a Δ D Y w B'} {full : Bool} {P : U.Reading full} {Q : V.Reading full}
  {σ : Cell a} {R : Relation U V} (p : Look P Q σ R n)
  {v v' : U.G.V} {z z' : V.G.V} {c : CoreContact U.G.C} {c' : CoreContact V.G.C}

include p in
theorem amounts (hk : k < n) (hr : R k c.val.1 c'.val.1) (ht : R k c.val.2 c'.val.2) :
    U.Z.capacity c = V.Z.capacity c' ∧ ∀ j, U.Z.group j = σ → U.amount c j = V.amount c' j := by
  have ha := p.widen hk.le hr
  have hb := p.widen hk.le ht
  have hs := p.columns hk hr hb
  have hc : (∑ j, U.amount c j) = (∑ j, V.amount c' j) := by
    rw [P.total, Q.total, hs, p.counts ha]
  have hd : contactDepth U.Z.base unitEnds c = contactDepth V.Z.base unitEnds c' :=
    congrArg₂ max (p.base ha) (p.base hb)
  constructor
  · change (∑ j, U.amount c j) / 2 ^ (contactDepth U.Z.base unitEnds c) + 1 / U.g =
      (∑ j, V.amount c' j) / 2 ^ (contactDepth V.Z.base unitEnds c') + 1 / V.g
    rw [hc, hd, p.margin]
  · intro j hj
    rw [P.weight, Q.weight, hs]
    simp only [pat, p.tag ha j hj]

include p in
theorem siblings (hk : k + 1 < n) (hr : R k v z) : Siblings U V σ R k v z := by
  intro c t he
  have hm : unitEnds c (!t) ∈ U.G.C v := he ▸ Chart.partner_mem U.G.cs c t
  obtain ⟨j, hj, _⟩ := (P.core _ _).mp hm
  let w := V.post.nav z j
  have ht : R (k + 1) (unitEnds c (!t)) w := hj ▸ p.next hr j
  have hm' := (p.core (by omega) hr (p.widen hk.le ht)).mp hm
  have hl := p.labels (by omega) hr (p.widen hk.le ht)
  have hv : R (k + 1) (unitEnds c t) z := he.symm ▸ p.widen (by omega) hr
  cases t
  · let c' : CoreContact V.G.C := ⟨(z, w), hm'⟩
    exact ⟨c', rfl, ht, hl, p.amounts (c' := c') hk hv ht⟩
  · let c' : CoreContact V.G.C := ⟨(w, z), V.G.cs _ _ hm'⟩
    exact ⟨c', rfl, ht, hl, p.amounts (c' := c') hk ht hv⟩

include p in
theorem side (hn : k < n) (hD : 0 < D) (delayed : full = false → h - a ≤ 32 * Nat.clog 2 (2 * D)) :
    SurveySide U V σ R k := by
  refine ⟨p.mix, fun _ _ _ hr hi => p.base (p.widen (hi.trans hn.le) hr),
    fun _ _ _ hr hi => p.load (p.widen (hi.trans hn.le) hr), ?_, ?_, ?_⟩
  · intro i v z hr hi t ht hd
    have hm : t ∈ U.adj full v := by
      by_cases he : full = true
      · simpa [adj, he] using ht
      have h' := delayed (by simpa using he)
      have hc : t ∈ U.G.C v := by
        by_contra hbad
        simp only [delay, resetDelay, hbad, ite_false] at hd
        omega
      simpa [adj, he] using hc
    obtain ⟨j, hj, _⟩ := (P.links _ _).mp hm
    let t' := V.post.nav z j
    have ht' : R (i + 1) t t' := hj ▸ p.next hr j
    have hh := p.widen (by omega : i + 1 ≤ n) ht'
    have he := (p.links (by omega) hr hh).mp hm
    have hc := p.core (by omega) hr hh
    refine ⟨?_, t', ?_, ?_, ht'⟩
    · unfold delay resetDelay
      apply Nat.mul_pos (by decide)
      apply Nat.clog_pos (by decide)
      have := U.hΔ
      split_ifs <;> omega
    · unfold adj at he
      split at he <;> first | exact he | exact V.G.sub _ he
    · simp only [delay, resetDelay, hc]
  · intro i v z hr hi
    exact p.siblings (by omega) hr
  · intro i v z hr hi e t hx hv
    obtain ⟨f, hz, hb, hs, he⟩ := U.transfer V hv (p.tag (p.widen (by omega) hr) _ hx)
    have ht := p.next hr (U.post.index v (Scheme.side U.G e (!t)))
    have eh := U.stub_nav e t
    have fh := V.stub_nav f t
    dsimp only at eh fh
    rw [hv] at eh
    rw [hz] at fh
    rw [eh, he, fh] at ht
    exact ⟨f, hz, ⟨hb, hs, p.labels (by omega) hr (p.widen (by omega) ht)⟩, ht⟩

include p in
theorem region (hn : k < n) (hD : 0 < D) (delayed : full = false → h - a ≤ 32 * Nat.clog 2 (2 * D)) :
    Region U V σ R k :=
  ⟨⟨p.side hn hD delayed, p.symm.side hn hD delayed⟩, p.widen,
    fun r s => p.same (p.widen hn.le r) (p.widen hn.le s),
    fun h r s => p.labels (h.trans hn) r (p.widen hn.le s)⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup.Look
end

/-! # The explicit reset selected by a template's controller -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Encodes
open Packing History.Reset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ}
  {A : Template F} {G : HostNet F L A.scheme.h u} {r : A.format.obj}
  (p : A.Encodes r G) {a t Δ D Y w Z k d : ℕ} {W ε : ℝ}

def margin (Δ : ℕ) := 2 * Δ * 2 ^ (32 * Nat.clog 2 (2 * Δ))

theorem margin_eq (Δ : ℕ) : (margin Δ : ℝ) = reserveCount Δ := by simp [margin, reserveCount]

variable (ok : Fits (G := G) a t Δ D (margin Δ) Z k d W ε) (enough : 4 * coreBins Δ ≤ Y)
  (space : Y ^ 2 * w ≤ 2 ^ t) (unit : (u : ℝ) / W ≤ 1 / (2 : ℝ) ^ t)

def elected : Setup A.scheme A.scheme.h u a Δ D Y w W where
  T := T
  x := x
  y := y
  L := L
  G := G
  r := r.1
  post := p.post
  chart := p.resetChart
  k := t
  g := margin Δ
  ε := ε
  Z := p.resetSchedule ok
  bound := (p.resetSchedule ok).reserve G.cs G.sub ok.corePos ok.cdeg enough (margin_eq _)
  hu := ok.width
  hB := ok.capacity
  hΔ := ok.corePos
  deg := ok.cdeg
  space := space
  unit := unit

def reading : (p.elected ok enough space unit).Reading A.full :=
  Setup.reading _ r.2 p rfl rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Encodes
end

/-!
# Short records for the reset controller

The mixer and full contact totals are selected once. A subsequent
lookup uses one group of blocks at every host reached by a short
walk, with a Boolean mask for coincidences of host names.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
open Coloring
open scoped Classical
variable {F : Type} (A : Template F) (a k : ℕ) (ha : a ≤ A.scheme.h)
local notation "S" => A.scheme

abbrev summary := Format.pair (.addr A.scheme.h) (.vec A.scheme.m (A.Statistics k))
abbrev pair := A.format.pair (summary A k)
abbrev data := Format.pair (.addr A.scheme.ℓ) (.addr A.count)
abbrev row := (A.Statistics k).pair ((Group.Flags A.scheme.d).pair (.vec (A.scheme.h - a) (data A)))
abbrev bank := Fmt.groups A.scheme.m A.scheme.d a (row A a k)

def packet (x : (pair A k).obj) : (bank A a k).obj :=
  fun v => (A.nav x.1 v, fun i => (x.2.2 v, A.flags x.1 v, fun j =>
    let b := cellIndex _ (Mixing.original A.scheme.h a ha x.2.1 i j)
    ((x.1.1 v).2 b, A.counter x.1 v b)))

abbrev coincides (d n : ℕ) := Format.vec ((d + 1) * n) (.vec ((d + 1) * n) .bit)

def mask (n : ℕ) (r : A.format.obj) (v : B A.scheme.m) : (coincides A.scheme.d n).obj :=
  fun i j => decide (Neighborhood.walks n (A.nav r) v i = Neighborhood.walks n (A.nav r) v j)

abbrev sample (n t : ℕ) :=
  Format.pair (.pair .bit (.addr t)) (.pair (.pair (.addr A.scheme.h) (.addr a))
    (.pair (coincides A.scheme.d n) (Window.Walks n A.scheme.d (row A a k))))

def look (n t : ℕ) (x : (pair A k).obj) (v : B (A.scheme.m + t)) (i : B a) :
    (sample A a k n t).obj :=
  let p := Match.rowIndex A.scheme.m t v
  ((A.live x.1 p.1, p.2), (x.2.1, i), mask A n x.1 p.1, (Window.reads n (packet A a k ha x) p.1).2 i)

abbrev output (D : Template F) :=
  (data D).pair (.vec D.scheme.k (.vec D.scheme.e (BatchDescent.Trail.pointer S 0)))

abbrev whole (D : Template F) := D.format.pair (BatchDescent.Trail.controls S D.scheme 0)

def part (D : Template F) (x : (whole A D).obj) (v : B D.scheme.m) (i : B D.scheme.h) :
    (output A D).obj :=
  (((x.1.1 v).2 i, D.counter x.1 v i), x.2 v i)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
end

/-! # Representation of an elected reset by its short and long records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
open Coloring Packing
open scoped Classical
variable {F : Type} [Field F] (A : Template F) {u a Δ D Y w : ℕ} {W : ℝ}
  (U : Setup A.scheme A.scheme.h u a Δ D Y w W)

structure Board (k : ℕ) where
  read : U.Reading A.full
  tape : (Tile.pair A k).obj
  nav : ∀ v i, U.post.host (U.post.nav v i) = A.nav tape.1 (U.post.host v) i
  live : ∀ i, A.live tape.1 i = true ↔ i ∈ Set.range U.post.host
  frozen : ∀ v, A.frozen tape.1 (U.post.host v) = true ↔ U.G.frozen v
  flags : ∀ v, read.flags v = A.flags tape.1 (U.post.host v)
  counts : ∀ v j, read.counts v j = ((tape.2.2 (U.post.host v)).2 j).val
  depth : ∀ v, U.Z.base v = (tape.2.2 (U.post.host v)).1.val
  mix : U.Z.π = Packing.menu A.scheme.h tape.2.1
  margin : U.g = reserveCount Δ
  block : ∀ x, U.post.block x = cellIndex _ x
  tag : ∀ v x, U.tag v x = (tape.1.1 (U.post.host v)).2 (cellIndex _ x)
  load : ∀ v x, U.G.load v x = A.load (A.counter tape.1 (U.post.host v) (cellIndex _ x))
  park : ∀ v x, push U.G.park U.L.charge (v, x) = A.park (A.counter tape.1 (U.post.host v) (cellIndex _ x))
  past : ∀ v x, U.G.past (v, x) = A.past (A.counter tape.1 (U.post.host v) (cellIndex _ x))

variable {A} {T : Type} [Fintype T] {x y : Wire} {L : Fringe x y T} {G : HostNet F L A.scheme.h u}
  {r : A.format.obj} (p : A.Encodes r G) {t Z k d : ℕ} {ε : ℝ}
  (ok : Template.Encodes.Fits (G := G) a t Δ D (Template.Encodes.margin Δ) Z k d W ε)
  (enough : 4 * coreBins Δ ≤ Y) (space : Y ^ 2 * w ≤ 2 ^ t) (unit : (u : ℝ) / W ≤ 1 / (2 : ℝ) ^ t)

def electedBoard : Board A (p.elected ok enough space unit) k where
  read := p.reading ok enough space unit
  tape := (r, A.mixerChoice a t Δ D u _ Z k d ok.depth W r,
    fun v => (A.baseDepth a t Δ D Z k d W r v, A.unitCount r v))
  nav := p.host_nav
  live := p.live
  frozen := p.frozen
  flags _ := rfl
  counts _ _ := rfl
  depth := p.reset_depth ok
  mix := p.reset_mixer ok
  margin := Template.Encodes.margin_eq Δ
  block := p.block
  tag v x := congrArg (r.1 (p.post.host v)).2 (p.block x)
  load v x := (p.load v x).symm.trans (by rw [p.block]; rfl)
  park v x := (p.park v x).symm.trans (by rw [p.block]; rfl)
  past v x := (p.past v x).symm.trans (by rw [p.block]; rfl)

namespace Board
variable {U} (b : Board A U k) (v : U.G.V)

def node (p : List (B A.scheme.d)) := Window.visit U.post.nav v p

include b in
theorem at_node (p : List (B A.scheme.d)) :
    U.post.host (node v p) = Window.visit (A.nav b.tape.1) (U.post.host v) p := by
  induction p with
  | nil => rfl
  | cons j p ih =>
    rw [show node v (j::p) = U.post.nav (node v p) j from rfl, b.nav, ih]
    rfl

def localRow (σ : Cell a) :=
  ((Tile.packet A a k U.groups b.tape) (U.post.host v)).2 (cellIndex a σ)

theorem original (x : Cell A.scheme.h) :
    Mixing.original A.scheme.h a U.groups b.tape.2.1 (cellIndex _ (U.Z.group x))
      (cellIndex _ (splitCell a U.groups (U.Z.π x)).2) = x := by
  simp only [Mixing.original, Mixing.merge, Equiv.symm_apply_apply, ← b.mix]
  change U.Z.π.symm ((splitCell a U.groups).symm (splitCell a U.groups (U.Z.π x))) = x
  simp

end Board
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

/-! # Decoding a short parent hop and appending a hardware address -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
open Coloring Packing Finset
open scoped Classical

namespace Child
variable {m d k l : ℕ} (r : (Input m d k l).obj)

theorem follow_hop (x : B m) (p : Option (B d)) :
    follow r.1 x (BatchDescent.Trail.hop d p) = p.elim x (r.1 x) := by
  cases p <;> simp [follow, BatchDescent.Trail.hop]

theorem build_hop (x : B (m + k)) (j : B l) (p : Option (B d)) (z : B k)
    (he : ((r.2 x).2 j).2 = (BatchDescent.Trail.hop d p, z)) :
    let v := (Match.rowIndex m k x).1
    (build m d k l r).1 x j = (Match.rowIndex m k).symm (p.elim v (r.1 v), z) := by
  simp only [build, he, follow_hop]

theorem build_stay (x : B (m + k)) (j : B l)
    (he : ((r.2 x).2 j).2 = (BatchDescent.Trail.hop d none, (Match.rowIndex m k x).2)) :
    (build m d k l r).1 x j = x :=
  (build_hop r x j none _ he).trans ((Match.rowIndex m k).symm_apply_apply _)

end Child

namespace Board
variable {F : Type} [Field F] {A : Template F} {u a Δ D Y w k : ℕ} {W : ℝ}
  {U : Setup A.scheme A.scheme.h u a Δ D Y w W} (b : Board A U k)

theorem parent_hop (v z : U.G.V) (h : z ∈ insert v (U.adj A.full v)) :
    (U.chart.label v z).elim (U.post.host v) (A.nav b.tape.1 (U.post.host v)) = U.post.host z := by
  have ht : z = v ∨ ∃ i, U.post.nav v i = z := by
    rcases mem_insert.mp h with he|he
    · exact .inl he
    obtain ⟨i, hi, _⟩ := (b.read.links _ _).mp he
    exact .inr ⟨i, hi⟩
  have he := label_spec U.post.nav ht
  rw [← b.read.chart] at he
  cases hm : U.chart.label v z with
  | none => simp only [hm, Option.elim_none] at he; exact congrArg U.post.host he
  | some i =>
    simp only [hm, Option.elim_some] at he
    exact (b.nav _ i).symm.trans (congrArg U.post.host he)

end Board
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Travel -/

/-! # A single path through the full and short trees of a tether -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Tether.Plan
open Finset
open scoped Classical

variable {V G I : Type} {r s w : ℕ} {sw : Detour.Switch (End V r s) w}
    (P : Plan sw G I)

abbrev length (w s : ℕ) := Detour.steps w + Nat.clog 2 s

def walk (i : I) (k : ℕ) :=
  if k < Detour.steps w then (P.group i, sw.path (P.ok i) k)
  else P.climb (k - Detour.steps w) i

theorem low (i : I) {k : ℕ} (h : k ≤ Detour.steps w) :
    P.walk i k = (P.group i, sw.path (P.ok i) k) := by
  unfold walk
  rcases h.eq_or_lt with rfl|hk
  · simp [climb]
  · exact if_pos hk

theorem high (i : I) (k : ℕ) : P.walk i (Detour.steps w + k) = P.climb k i := by
  simp [walk]

@[simp] theorem walk_first (i : I) : P.walk i 0 = P.terminal i := by
  rw [low _ _ (Nat.zero_le _), Detour.Switch.path_zero]; rfl

@[simp] theorem walk_last (i : I) : P.walk i (length w s) = P.frozen i := by
  unfold length
  rw [high, climb, Tree.climb_top]; rfl

theorem walk_step (i : I) (k : Fin (length w s)) :
    (P.walk i k.val, P.walk i (k.val + 1)) =
      P.supply ((finSumFinEquiv.symm k).map (fun t => (t, i)) (fun t => (t, i))) := by
  obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective k
  rw [Equiv.symm_apply_apply]
  rcases t with t|t
  · change (P.walk i t.val, P.walk i (t.val + 1)) = P.cold (t, i)
    rw [low _ _ t.isLt.le, low _ _ t.isLt]; rfl
  · change (P.walk i (Detour.steps w + t.val), P.walk i (Detour.steps w + t.val + 1)) = P.hot (t, i)
    rw [Nat.add_assoc, high, high]; rfl

theorem walk_simple (i : I) {k l : ℕ} (hk : k ≤ length w s) (hl : l ≤ length w s)
    (he : P.walk i k = P.walk i l) : k = l := by
  have cold {j q : ℕ} (hj : j ≤ Detour.steps w) (hq : q ≤ Detour.steps w)
      (h : P.walk i j = P.walk i q) : j = q := by
    rw [low _ _ hj, low _ _ hq] at h
    have e := (Prod.mk.inj h).2
    apply sw.path_inj _ hj hq _ e
    have ho := congrArg Detour.owner e
    rw [sw.path_owner, sw.path_owner] at ho
    cases a : Detour.Switch.side w j <;> cases b : Detour.Switch.side w q <;> simp_all
  have tip {j q : ℕ} (hj : j < Detour.steps w) (hq : Detour.steps w ≤ q)
      (h : P.walk i j = P.walk i q) : False := by
    have ho := congrArg (fun t => Detour.owner t.2) h
    simp only [walk, if_pos hj, if_neg hq.not_gt, climb, sw.path_owner] at ho
    cases e : Detour.Switch.side w j
    · simp [e, Detour.owner] at ho
    · have hu : P.walk i q = P.walk i (Detour.steps w) := by
        rw [walk, if_neg hq.not_gt, low _ _ le_rfl, sw.path_last]
        unfold climb
        have ht : (Sum.inr (P.src i, Tree.tip (P.pin i)) : End V r s) =
            .inr (P.src i, Tree.climb (P.pin i) (q - Detour.steps w)) := by
          simpa [e, Detour.owner] using ho
        rw [ht]
      exact hj.ne (cold hj.le le_rfl (h.trans hu))
  by_cases a : k < Detour.steps w <;> by_cases b : l < Detour.steps w
  · exact cold a.le b.le he
  · exact (tip a (by omega) he).elim
  · exact (tip b (by omega) he.symm).elim
  · simp only [walk, if_neg a, if_neg b, climb, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, true_and] at he
    unfold length at hk hl
    have eq := congrArg Fin.val (Tree.climb_injective (P.pin i)
      (a₁ := ⟨k - Detour.steps w, by omega⟩) (a₂ := ⟨l - Detour.steps w, by omega⟩) he)
    change k - Detour.steps w = l - Detour.steps w at eq
    omega

end OAI.LinearAlgebra.MatrixExponent.Packing.Tether.Plan
end

/-!
# The directed layout of the restored network

Input tethers run from core to border and output tethers run in
reverse. This preserves direction at every surviving port.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet.Restore
open Assembly.Restore Finset
open scoped Classical

variable {F T : Type} [Fintype T] {a b x y : Wire} {h u D r s : ℕ}
  {L : Fringe x y T} {G : HostNet F L h u} (A : G.Restore D r s)
  (B : Border F T a b x y) (he : L.tensor = B.tensor)

local notation "H" => B.attach G.diagram
local notation "n" => Tether.Plan.length (Tether.width D r s) s

private theorem length_pos : 0 < n := by unfold Tether.Plan.length Detour.steps; omega

def travel (i : slots x ⊕ slots y) (j : ℕ) :=
  A.plan.walk i (if i.isRight then n - j else j)

private theorem travel_start (i : slots x ⊕ slots y) (he : L.tensor = B.tensor) :
    A.travel i 0 = A.owner ((H).source (.inr i)) := by
  cases i with
  | inl i => exact A.plan.walk_first _
  | inr j =>
    change A.plan.walk (.inr j) n = A.toFrozen (B.tensor (.inr j))
    rw [Tether.Plan.walk_last, A.frozen_eq, he]

private theorem travel_last (i : slots x ⊕ slots y) (he : L.tensor = B.tensor) :
    A.travel i n = A.owner ((H).target (.inr i)) := by
  cases i with
  | inl i =>
    change A.plan.walk (.inl i) n = A.toFrozen (B.tensor (.inl i))
    rw [Tether.Plan.walk_last, A.frozen_eq, he]
  | inr j =>
    change A.plan.walk (.inr j) (n - n) = A.plan.terminal (.inr j)
    rw [Nat.sub_self, Tether.Plan.walk_first]

def route : Chain H (Cell h × A.Space) where
  owner := A.owner
  turns := Sum.elim (fun _ => 0) (fun _ => n - 1)
  node := Sum.elim (fun e i => if i = 0 then (A.oldCore e).1 else (A.oldCore e).2) A.travel
  start
    | .inl _ => rfl
    | .inr i => A.travel_start B i he
  finish
    | .inl _ => rfl
    | .inr i => by
      change A.travel i (n - 1 + 1) = _
      rw [Nat.sub_add_cancel length_pos]
      exact A.travel_last B i he

local notation "C" => A.route B he

private def index (i : slots x ⊕ slots y) : Fin (n - 1 + 1) ≃ Fin n :=
  (finCongr (Nat.sub_add_cancel length_pos)).trans (if i.isRight then Fin.revPerm else .refl _)

private def into : (C).Edge → A.Wires
  | ⟨.inl e, _⟩ => .inr e
  | ⟨.inr i, j⟩ =>
    .inl ((finSumFinEquiv.symm (index i j)).map (fun k => (k, i)) (fun k => (k, i)))

private def pick : A.Wires → (C).Edge
  | .inr e => ⟨.inl e, ⟨0, Nat.zero_lt_succ _⟩⟩
  | .inl (.inl (j, i)) => ⟨.inr i, (index i).symm (finSumFinEquiv (.inl j))⟩
  | .inl (.inr (j, i)) => ⟨.inr i, (index i).symm (finSumFinEquiv (.inr j))⟩

def arrows : (C).Edge ≃ A.Wires where
  toFun := A.into B he
  invFun := A.pick B he
  left_inv := by
    rintro ⟨e|i, j⟩
    · have hz : (j : Fin 1) = 0 := Fin.eq_zero j
      cases hz; rfl
    · obtain ⟨k, hk⟩ := ((index (D := D) (r := r) (s := s) i).symm).surjective j
      subst j
      obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective k
      cases k <;> simp [pick, into]
  right_inv := by rintro ((⟨k, i⟩|⟨k, i⟩)|e) <;> simp [pick, into]

theorem links (e : (C).Edge) :
    ((C).src (.inr e), (C).dst (.inr e)) = A.supply (A.arrows B he e) ∨
    ((C).src (.inr e), (C).dst (.inr e)) = (A.supply (A.arrows B he e)).swap := by
  rcases e with ⟨e|i, k⟩
  · have hz : (k : Fin 1) = 0 := Fin.eq_zero k
    cases hz; exact .inl rfl
  · let j : Fin n := index i k
    let g := A.plan.supply ((finSumFinEquiv.symm j).map (fun k => (k, i)) (fun k => (k, i)))
    have eq : g = (A.plan.walk i j.val, A.plan.walk i (j.val + 1)) := (A.plan.walk_step i j).symm
    change (A.travel i k.val, A.travel i (k.val + 1)) = g ∨
      (A.travel i k.val, A.travel i (k.val + 1)) = g.swap
    rw [eq]
    cases i with
    | inl i => exact .inl rfl
    | inr i =>
      right
      have hk : k.val < n - 1 + 1 := k.isLt
      have hp : 0 < n := length_pos
      have eqj : j.val = n - (k.val + 1) := rfl
      change (A.plan.walk _ (n - k.val), A.plan.walk _ (n - (k.val + 1))) =
        (A.plan.walk _ (j.val + 1), A.plan.walk _ j.val)
      rw [eqj, show n - (k.val + 1) + 1 = n - k.val by omega]

theorem simple (hc : ∀ e, (A.oldCore e).1 ≠ (A.oldCore e).2)
    {e : (H).E} {i j : ℕ} (hi : i ≤ (C).turns e + 1) (hj : j ≤ (C).turns e + 1)
    (hij : (C).node e i = (C).node e j) : i = j := by
  cases e with
  | inl e =>
    change i ≤ 1 at hi
    change j ≤ 1 at hj
    interval_cases i <;> interval_cases j <;> first | rfl | exact (hc e hij).elim | exact (hc e hij.symm).elim
  | inr t =>
    change i ≤ n - 1 + 1 at hi
    change j ≤ n - 1 + 1 at hj
    rw [Nat.sub_add_cancel length_pos] at hi hj
    change A.travel t i = A.travel t j at hij
    unfold travel at hij
    split_ifs at hij
    · have := A.plan.walk_simple t (Nat.sub_le _ _) (Nat.sub_le _ _) hij
      omega
    · exact A.plan.walk_simple t hi hj hij

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet.Restore
end

/-! # All charge estimates for the directed restoration -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet.Restore
open Assembly.Restore Finset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {a b x y : Wire} {h u D r s : ℕ}
  {L : Fringe x y T} {G : HostNet F L h u} (A : G.Restore D r s)
  (B : Border F T a b x y) (he : L.tensor = B.tensor)
  (cap : ∀ t, ((B.attach G.diagram).arity (.inr t) : ℝ) ≤ L.charge t)

local notation "H" => B.attach G.diagram
local notation "C" => A.route B he

theorem route_support (e : (C).graph.E) :
    ((C).graph.target e).1 = ((C).graph.source e).1 ∧
      ((C).graph.target e).2 ∈ A.adj ((C).graph.source e).2 := by
  let P (z : (Cell h × A.Space) × (Cell h × A.Space)) :=
    z.2.1 = z.1.1 ∧ z.2.2 ∈ A.adj z.1.2
  change P ((C).src (.inr e), (C).dst (.inr e))
  have l := A.support (A.arrows B he e)
  rcases A.links B he e with hh|hh <;> rw [hh]
  · exact ⟨l.1.symm, l.2⟩
  · exact ⟨l.1, Tether.adj_symm _ _ G.cs _ _ l.2⟩

theorem route_loopless (hl : ∀ e, G.src e ≠ G.dst e) (e : (C).graph.E) :
    (C).graph.source e ≠ (C).graph.target e := by
  have hc (e : G.diagram.E) : (A.oldCore e).1 ≠ (A.oldCore e).2 := by
    intro hp
    have h := A.core_injective hp
    rw [G.units.left, G.units.right] at h
    exact hl _ (congrArg Prod.fst h)
  intro hh
  exact Nat.ne_of_lt (Nat.lt_succ_self _) (A.simple B he hc e.2.isLt.le e.2.isLt hh)

theorem route_arity (v : Cell h × A.Space) :
    (C).graph.arity v = exterior H A.owner v + Packing.degree A.supply v := by
  let pair := fun e : (C).Edge => ((C).src (.inr e), (C).dst (.inr e))
  have eq : Packing.degree pair v = Packing.degree A.supply v := by
    simp only [degree_sum]
    apply Fintype.sum_equiv (A.arrows B he)
    intro e
    unfold pair
    rcases A.links B he e with he|he <;> rw [he]
    exact Nat.add_comm _ _
  have push_id {X : Type} [Fintype X] (l : X → ℝ) (x : X) : push id l x = l x := by simp [push]
  have hh := site_arity (C).graph id v
  rw [push_id] at hh
  change ((C).graph.arity v : ℝ) = (exterior H A.owner v : ℝ) + Packing.degree pair v at hh
  rw [eq] at hh
  exact_mod_cast hh

abbrev board : Rounds.Board F a b h where
  V := A.Space
  diagram := (C).graph
  place := Prod.swap
  one := Prod.swap_injective
  adj := A.adj
  sym := Tether.adj_symm A.sw G.C G.cs
  edge := A.route_support B he
  charge := A.charge
  cover v := by
    rw [A.route_arity B he, Nat.cast_add]
    exact add_le_add_left (A.exterior_covers B cap v) _

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet.Restore
end

/-! # Anchors of the core, contact trees and splitting trees -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet.Restore
open Assembly.Restore
open scoped Classical

variable {F T : Type} [Fintype T] {a b x y : Wire} {h u D r s : ℕ}
  {L : Fringe x y T} {G : HostNet F L h u} (A : G.Restore D r s)
  (B : Border F T a b x y) (he : L.tensor = B.tensor)

local notation "H" => B.attach G.diagram
local notation "C" => A.route B he

def root (v : Cell h × A.Space) : Cell h × A.Space :=
  (v.1, (Detour.owner v.2).elim Tether.core (fun p => Tether.member p.1))

omit [Fintype T] in
theorem root_owner (v : G.diagram.V ⊕ T) : A.root (A.owner v) = A.owner v := by cases v <;> rfl

omit [Fintype T] in
theorem owner_inj (hp : Function.Injective G.units.place) : Function.Injective A.owner := by
  rintro (v|t) (w|z) e
  · exact congrArg Sum.inl (hp (A.core_injective e))
  · cases (congrArg Prod.snd e)
  · cases (congrArg Prod.snd e)
  · exact congrArg Sum.inr (A.frozen_injective e)

omit [Fintype T] in
theorem root_walk (i : slots x ⊕ slots y) (k : ℕ) :
    A.root (A.plan.walk i k) = A.plan.terminal i ∨ A.root (A.plan.walk i k) = A.plan.frozen i := by
  unfold Tether.Plan.walk
  split
  · unfold root
    simp only [Detour.Switch.path_owner]
    split <;> first | exact .inl rfl | exact .inr rfl
  · exact .inr rfl

omit [Fintype T] in
theorem travel_eq {i j : slots x ⊕ slots y} (hi : i.isRight = j.isRight)
    (hc : portEnd G.diagram i = portEnd G.diagram j) (ht : L.tensor i = L.tensor j) :
    A.travel i = A.travel j := by
  have hf : G.far i = G.far j := congrArg G.units.place hc
  have hp := (A.outlet i j ht).mpr hf
  funext k
  simp only [travel, hi, Tether.Plan.walk, Tether.Plan.climb, plan, ht, hf, hp]

theorem agree (e e' : (H).E) (hv : (H).source e = (H).source e')
    (hw : (H).target e = (H).target e') :
    (C).turns e = (C).turns e' ∧ (C).node e = (C).node e' := by
  rcases e with e|i|j <;> rcases e' with e'|i'|j' <;>
    first | exact (Sum.inl_ne_inr hv).elim | exact (Sum.inr_ne_inl hv).elim |
      exact (Sum.inl_ne_inr hw).elim | exact (Sum.inr_ne_inl hw).elim | skip
  · have es : G.diagram.source e = G.diagram.source e' := Sum.inl.inj hv
    have et : G.diagram.target e = G.diagram.target e' := Sum.inl.inj hw
    exact ⟨rfl, by simp [route, oldCore, es, et]⟩
  · refine ⟨rfl, A.travel_eq (i := .inl i) (j := .inl i') rfl (Sum.inl.inj hv) ?_⟩
    rw [he]; exact Sum.inr.inj hw
  · refine ⟨rfl, A.travel_eq (i := .inr j) (j := .inr j') rfl (Sum.inl.inj hw) ?_⟩
    rw [he]; exact Sum.inr.inj hv

def frame (hp : Function.Injective G.units.place) (hl : ∀ e, G.src e ≠ G.dst e) : (C).Frame where
  root := A.root
  one := A.owner_inj hp
  fix := A.root_owner
  agrees := A.agree B he
  simple := by
    intro e i j hi hj hij
    refine A.simple B he ?_ hi hj hij
    intro e he
    have hh := A.core_injective he
    rw [G.units.left, G.units.right] at hh
    exact hl _ (congrArg Prod.fst hh)
  atJoint := by
    rintro ⟨e|q, j⟩
    · exact Fin.elim0 j
    · let k := if q.isRight then Tether.Plan.length (Tether.width D r s) s - (j.val + 1) else j.val + 1
      have ht := A.root_walk q k
      rw [A.frozen_eq, he] at ht
      cases q
      · exact ht
      · exact ht.symm

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet.Restore
end

/-!
# Local names for the tether switch

A location splits into its old host and a suffix of bounded size.
Number the switch pins using the channel leading to the remote host
and its suffix. No ordering of the long host addresses is involved.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Packing Coloring Finset
open History.Reset
open scoped Classical

def Template.Encodes.fullChart {F T : Type} [Field F] [Fintype T] {x y : Wire}
    {L : Fringe x y T} {u : ℕ} {D : Template F} {G : HostNet F L D.scheme.h u}
    {r : D.format.obj} (p : D.Encodes r G) (full : D.full = true) : Chart G.N D.scheme.d :=
  chart p.post.nav fun v w he => by
    have hm : w ∈ D.adj G v := by simpa [Template.adj, full] using he
    obtain ⟨i, hi, _⟩ := (p.edge v w).mp hm
    exact ⟨i, p.post.host.injective ((p.host_nav v i).trans hi)⟩

namespace Restore
variable {V V' : Type} {r s w d m D : ℕ}

def ends : Tether.End V r s ≃ V × Tether.End Unit r s where
  toFun
    | .inl v => (v, .inl ())
    | .inr ((v, i), p) => (v, .inr (((), i), p))
  invFun
    | (v, .inl _) => .inl v
    | (v, .inr ((_, i), p)) => .inr ((v, i), p)
  left_inv := by rintro (v|⟨⟨v, i⟩, p⟩) <;> rfl
  right_inv := by rintro ⟨v, _|⟨⟨_, i⟩, p⟩⟩ <;> rfl

def cells : Tether.Host V r s w ≃ V × Tether.Host Unit r s w where
  toFun
    | .inl x => ((ends x).1, .inl (ends x).2)
    | .inr (x, i) => ((ends x).1, .inr ((ends x).2, i))
  invFun
    | (v, .inl x) => .inl (ends.symm (v, x))
    | (v, .inr (x, i)) => .inr (ends.symm (v, x), i)
  left_inv := by rintro (x|⟨x, i⟩) <;> simp
  right_inv := by rintro ⟨v, x|⟨x, i⟩⟩ <;> simp

def bits (r s w : ℕ) := Nat.clog 2 (Fintype.card (Tether.Host Unit r s w))

def suffix (r s w : ℕ) : Tether.Host Unit r s w ↪ B (bits r s w) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]; exact Nat.le_pow_clog (by decide) _))

def host (e : V ↪ B m) (r s w : ℕ) : Tether.Host V r s w ↪ B (m + bits r s w) :=
  cells.toEmbedding.trans ((e.prodMap (suffix r s w)).trans (Match.rowIndex _ _).symm.toEmbedding)

theorem host_parts (e : V ↪ B m) (x : Tether.Host V r s w) :
    Match.rowIndex _ _ (host e r s w x) = (e (cells x).1, suffix r s w (cells x).2) :=
  (Match.rowIndex _ _).apply_symm_apply _

theorem near_iff (N : V → Finset V) (x y : Tether.End V r s) :
    y ∈ Tether.near N r s x ↔ (ends y).1 ∈ N (ends x).1 ∧ (ends y).2.isLeft ≠ (ends x).2.isLeft := by
  rcases x with v | ⟨⟨v, i⟩, k⟩ <;> rcases y with u | ⟨⟨u, j⟩, l⟩ <;> simp [Tether.near, ends]

variable {N : V → Finset V} (H : Chart N d)

def pinKey (x : Tether.End V r s) :
    ↥(Tether.near N r s x) ↪ Option (B d) × Tether.End Unit r s where
  toFun y := (H.label (ends x).1 (ends y.val).1, (ends y.val).2)
  inj' p q eq := by
    obtain ⟨hl, hp⟩ := Prod.mk.inj eq
    exact Subtype.ext (ends.injective (Prod.ext (H.inj _ (mem_insert_of_mem ((near_iff ..).mp p.property).1)
      (mem_insert_of_mem ((near_iff ..).mp q.property).1) hl) hp))

def pins (hd : ∀ v, (N v).card ≤ D) (x : Tether.End V r s) :
    ↥(Tether.near N r s x) ↪ Fin (Tether.width D r s) :=
  rank (pinKey H x) (by simpa using Tether.near_card N D hd x)

variable {N' : V' → Finset V'} (K : Chart N' d)
  {x : Tether.End V r s} {x' : Tether.End V' r s}

private theorem pin_maps (hs : H.Maps K (ends x).1 (ends x').1) (he : (ends x).2 = (ends x').2)
    (y : ↥(Tether.near N r s x)) :
    ∃ y' : ↥(Tether.near N' r s x'), pinKey H x y = pinKey K x' y' := by
  obtain ⟨hy, hc⟩ := (near_iff ..).mp y.property
  obtain ⟨v, hv, hk⟩ := hs _ hy
  let z := ends.symm (v, (ends y.val).2)
  have hz : ends z = (v, (ends y.val).2) := ends.apply_symm_apply _
  refine ⟨⟨z, (near_iff ..).mpr ?_⟩, ?_⟩
  · rw [hz, ←he]; exact ⟨hv, hc⟩
  · change (_, _) = (K.label _ (ends z).1, (ends z).2)
    rw [hz, hk]

theorem pins_eq (hd : ∀ v, (N v).card ≤ D) (hd' : ∀ v, (N' v).card ≤ D)
    (hs : H.Maps K (ends x).1 (ends x').1) (hs' : K.Maps H (ends x').1 (ends x).1)
    (he : (ends x).2 = (ends x').2)
    (y : ↥(Tether.near N r s x)) (y' : ↥(Tether.near N' r s x'))
    (hk : pinKey H x y = pinKey K x' y') : pins H hd x y = pins K hd' x' y' :=
  rank_eq (pin_maps H K hs he) (pin_maps K H hs' he.symm) hk

end Restore
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # Transport of restored adjacency between matching neighborhoods -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Packing Coloring History.Reset Finset
open scoped Classical

variable {V V' : Type} {r s d D : ℕ} {N : V → Finset V}
local notation "W" => Tether.width D r s

def sw (H : Chart N d) (hn : ∀ v u, u ∈ N v → v ∈ N u) (hd : ∀ v, (N v).card ≤ D) :
    Detour.Switch (Tether.End V r s) W :=
  ⟨Tether.near N r s, Tether.near_symm N hn, pins H hd⟩

theorem sw_eq {F T : Type} {a b : Wire} {h u : ℕ} {L : Fringe a b T}
    {G : HostNet F L h u} (H : Chart G.N d) (A : G.Restore D r s) (hpin : A.pins = pins H A.degree) :
    A.sw = sw H G.ns A.degree := by
  unfold HostNet.Restore.sw sw
  rw [hpin]

variable [Fintype V] (C : V → Finset V) (q : Detour.Switch (Tether.End V r s) (Tether.width D r s))

private def branch : Tether.End V r s → Tether.End V r s → Prop
  | .inl v, .inl w => w ∈ C v
  | .inr (i, p), .inr (j, t) => i = j ∧ t ∈ Tree.adj p
  | _, _ => False

private def linked : Tether.Host V r s W → Tether.Host V r s W → Prop
  | .inl x, .inl y => branch C x y
  | .inl x, .inr (y, t) => x = y ∧ t = Tree.root W
  | .inr (x, p), .inl y => x = y ∧ p = Tree.root W
  | .inr (x, p), .inr (y, t) => (x = y ∧ t ∈ Tree.adj p) ∨ ∃ h : y ∈ q.near x,
      Tree.tip (q.pin x ⟨y, h⟩) = p ∧ Tree.tip (q.pin y ⟨x, q.sym _ _ h⟩) = t

private theorem linked_iff (x y : Tether.Host V r s W) :
    y ∈ Tether.adj q C x ↔ linked C q x y := by
  rcases x with x|⟨x, p⟩ <;> rcases y with y|⟨y, t⟩
  · rcases x with x|⟨x, i⟩ <;> rcases y with y|⟨y, j⟩ <;>
      simp [Tether.adj, linked, branch]
    · change Sum.inl y ∈ (C x).image Sum.inl ↔ _
      simp
    · change Sum.inr (y, j) ∉ (C x).image Sum.inl
      simp
    · change Sum.inl y ∉ (Tree.adj i).image (fun k => Sum.inr (x, k))
      simp
    · change Sum.inr (y, j) ∈ (Tree.adj i).image (fun k => Sum.inr (x, k)) ↔ _
      simp [and_comm]
  · simp [Tether.adj, linked, eq_comm]
  · by_cases hp : p = Tree.root W <;> simp [Tether.adj, Detour.Switch.adj, hp, linked, eq_comm]
  · by_cases hp : p = Tree.root W <;> simp [Tether.adj, Detour.Switch.adj, hp, linked]
    all_goals
      refine or_congr (by tauto) ?_
      let : DecidableEq (Tether.End V r s) := Classical.typeDecidableEq _
      exact mem_filter_univ _

variable {C} (H : Chart N d) (hn : ∀ v u, u ∈ N v → v ∈ N u) (hd : ∀ v, (N v).card ≤ D)

/-- All restored neighbors project to the previous closed one-neighborhood. -/
theorem project (hc : ∀ v, C v ⊆ N v) {x y : Tether.Host V r s W}
    (h : y ∈ Tether.adj (sw H hn hd) C x) :
    (cells y).1 ∈ insert (cells x).1 (N (cells x).1) := by
  rw [linked_iff] at h
  rcases x with x|⟨x, p⟩ <;> rcases y with y|⟨y, t⟩
  · rcases x with v|⟨⟨v, i⟩, p⟩ <;> rcases y with u|⟨⟨u, j⟩, t⟩
    · exact mem_insert_of_mem (hc v h)
    · exact h.elim
    · exact h.elim
    · exact mem_insert.mpr (.inl (congrArg (fun z : V × Fin r => z.1) h.1.symm))
  · rw [h.1]; exact mem_insert_self _ _
  · rw [h.1]; exact mem_insert_self _ _
  · rcases h with ⟨rfl, _⟩|⟨hy, _⟩
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem ((near_iff N x y).mp hy).1

variable [Fintype V'] {N' C' : V' → Finset V'} (K : Chart N' d)
  (hn' : ∀ v u, u ∈ N' v → v ∈ N' u) (hd' : ∀ v, (N' v).card ≤ D)

structure LocalPair (v u : V) (v' u' : V') : Prop where
  same : v = u ↔ v' = u'
  full : u ∈ N v ↔ u' ∈ N' v'
  label : H.label v u = K.label v' u'
  forth : H.Maps K v v'
  back : K.Maps H v' v

omit [Fintype V] [Fintype V'] in
theorem LocalPair.pin {v u : V} {v' u' : V'} (h : LocalPair H K v u v' u')
    (x y : Tether.End Unit r s)
    (e : ends.symm (u, y) ∈ Tether.near N r s (ends.symm (v, x)))
    (e' : ends.symm (u', y) ∈ Tether.near N' r s (ends.symm (v', x))) :
    pins H hd _ ⟨_, e⟩ = pins K hd' _ ⟨_, e'⟩ := by
  apply pins_eq
  · simpa using h.forth
  · simpa using h.back
  · simp
  · change (H.label _ _, _) = (K.label _ _, _)
    simp [h.label]

theorem links_eq {v u : V} {v' u' : V'} (h : LocalPair H K v u v' u')
    (h' : LocalPair H K u v u' v') (hc : u ∈ C v ↔ u' ∈ C' v')
    (x y : Tether.Host Unit r s W) :
    cells.symm (u, y) ∈ Tether.adj (sw H hn hd) C (cells.symm (v, x)) ↔
      cells.symm (u', y) ∈ Tether.adj (sw K hn' hd') C' (cells.symm (v', x)) := by
  have heq (i j : Tether.End Unit r s) :
      ends.symm (v, i) = ends.symm (u, j) ↔ ends.symm (v', i) = ends.symm (u', j) := by
    simp [h.same]
  rw [linked_iff, linked_iff]
  rcases x with x|⟨x, p⟩ <;> rcases y with y|⟨y, t⟩
  · rcases x with _|⟨⟨_, i⟩, p⟩ <;> rcases y with _|⟨⟨_, j⟩, t⟩ <;>
      simp [cells, ends, linked, branch, h.same, hc]
  · exact and_congr (heq x y) Iff.rfl
  · exact and_congr (heq x y) Iff.rfl
  · refine or_congr (and_congr (heq x y) Iff.rfl) ?_
    have hm : ends.symm (u, y) ∈ Tether.near N r s (ends.symm (v, x)) ↔
        ends.symm (u', y) ∈ Tether.near N' r s (ends.symm (v', x)) := by simp [near_iff, h.full]
    constructor
    · rintro ⟨e, l, r⟩
      refine ⟨hm.mp e, ?_, ?_⟩
      · exact (congrArg Tree.tip (h.pin H hd K hd' x y e _)).symm.trans l
      · exact (congrArg Tree.tip (h'.pin H hd K hd' y x _ _)).symm.trans r
    · rintro ⟨e, l, r⟩
      refine ⟨hm.mpr e, ?_, ?_⟩
      · exact (congrArg Tree.tip (h.pin H hd K hd' x y _ e)).trans l
      · exact (congrArg Tree.tip (h'.pin H hd K hd' y x _ _)).trans r

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! # The base and short address of a moving tether -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Packing History.Reset

variable {V I U : Type} {r s w : ℕ} {q : Detour.Switch (Tether.End V r s) w}
  (P : Tether.Plan q U I)

private def front (i : I) := q.pin (.inl (P.dst i)) ⟨_, P.ok i⟩
private def back (i : I) := q.pin (.inr (P.src i, Tree.tip (P.pin i))) ⟨_, q.sym _ _ (P.ok i)⟩

private def arm (x : Tether.End V r s) (p : Fin w) (k : ℕ) : Tether.Host V r s w :=
  if k ≤ Nat.clog 2 w then .inr (x, Tree.climb p k) else .inl x

private theorem arm_cells (x : Tether.End V r s) (p : Fin w) (k : ℕ) :
    cells (arm x p k) = ((ends x).1, arm (ends x).2 p k) := by
  unfold arm
  split_ifs <;> rfl

private def position (j : Fin r) (x : Fin s) (p p' : Fin w) (k : ℕ) :
    Tether.Host Unit r s w :=
  if k ≤ Nat.clog 2 w + 1 then arm (.inl ()) p (Nat.clog 2 w + 1 - k)
  else if k < Detour.steps w then arm (.inr (((), j), Tree.tip x)) p' (k - (Nat.clog 2 w + 2))
  else .inl (.inr (((), j), Tree.climb x (k - Detour.steps w)))

private theorem split_walk (i : I) (k : ℕ) :
    cells (P.walk i k).2 =
      ((if k ≤ Nat.clog 2 w + 1 then P.dst i else (P.src i).1),
        position (P.src i).2 (P.pin i) (front P i) (back P i) k) := by
  have hc : q.path (P.ok i) k =
      if k ≤ Nat.clog 2 w + 1 then arm (.inl (P.dst i)) (front P i) (Nat.clog 2 w + 1 - k)
      else arm (.inr (P.src i, Tree.tip (P.pin i))) (back P i) (k - (Nat.clog 2 w + 2)) := rfl
  unfold Tether.Plan.walk position
  by_cases h : k < Detour.steps w
  · simp only [if_pos h, hc]
    split_ifs <;> rw [arm_cells] <;> rfl
  · have hn : ¬k ≤ Nat.clog 2 w + 1 := by unfold Detour.steps at h; omega
    simp only [if_neg h, if_neg hn]
    rfl

variable {F T F' T' : Type} {a b a' b' : Wire} {h u h' u' D d : ℕ}
  {L : Fringe a b T} {L' : Fringe a' b' T'}
  {G : HostNet F L h u} {G' : HostNet F' L' h' u'}
  (A : G.Restore D r s) (A' : G'.Restore D r s)
local notation "W" => Tether.width D r s

theorem travel_base (i : slots a ⊕ slots b) (k : ℕ) :
    (cells (A.travel i k).2).1 =
      if (if i.isRight then Tether.Plan.length W s - k else k) ≤ Nat.clog 2 W + 1
      then A.plan.dst i else (A.plan.src i).1 := by
  unfold HostNet.Restore.travel
  rw [split_walk]

theorem travel_suffix (H : Chart G.N d) (H' : Chart G'.N d)
    (pin : A.pins = pins H A.degree) (pin' : A'.pins = pins H' A'.degree)
    (i : slots a ⊕ slots b) (j : slots a' ⊕ slots b')
    (forward : LocalPair H H' (A.plan.dst i) (A.plan.src i).1 (A'.plan.dst j) (A'.plan.src j).1)
    (reverse : LocalPair H H' (A.plan.src i).1 (A.plan.dst i) (A'.plan.src j).1 (A'.plan.dst j))
    (hs : (A.plan.src i).2 = (A'.plan.src j).2) (hp : A.pin i = A'.pin j)
    (hi : i.isRight = j.isRight) (k : ℕ) :
    (cells (A.travel i k).2).2 = (cells (A'.travel j k).2).2 := by
  let x : Tether.End Unit r s := .inl ()
  let y : Tether.End Unit r s := .inr (((), (A.plan.src i).2), Tree.tip (A.pin i))
  have yh : ends.symm ((A'.plan.src j).1, y) = .inr (A'.plan.src j, Tree.tip (A'.pin j)) := by
    unfold y
    rw [hs, hp]
    rfl
  have e : ends.symm ((A.plan.src i).1, y) ∈ Tether.near G.N r s (ends.symm (A.plan.dst i, x)) := A.plan.ok i
  have e' : ends.symm ((A'.plan.src j).1, y) ∈ Tether.near G'.N r s (ends.symm (A'.plan.dst j, x)) := by
    rw [yh]; exact A'.plan.ok j
  have hf := forward.pin H A.degree H' A'.degree x y e e'
  have hb := reverse.pin H A.degree H' A'.degree y x (Tether.near_symm _ G.ns _ _ e)
    (Tether.near_symm _ G'.ns _ _ e')
  simp only [← pin, ← pin', yh] at hf hb
  change front A.plan i = front A'.plan j at hf
  have hb : back A.plan i = back A'.plan j := by
    let z : Tether.End G'.V r s := .inl (A'.plan.dst j)
    have aux (a b : Tether.End G'.V r s) (h : a = b)
        (e : z ∈ Tether.near G'.N r s a) (e' : z ∈ Tether.near G'.N r s b) :
        A'.pins a ⟨z, e⟩ = A'.pins b ⟨z, e'⟩ := by subst b; rfl
    exact hb.trans (aux _ _ yh _ _)
  have out : A.plan.pin i = A'.plan.pin j := hp
  simp only [HostNet.Restore.travel, split_walk, hi, hs, hf, hb, out]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-!
# Reading the full neighborhood from two-step walks

Equality of addresses is needed only once per host. The block
records see the resulting bits and the short edge masks.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Packing History.Reset
open scoped Classical

abbrev radius (d : ℕ) := (d + 1) * 2
abbrev Equalities (d : ℕ) := Format.vec (radius d) (.vec (radius d) .bit)
abbrev Preview (d : ℕ) := Format.pair (Equalities d) (.vec (radius d) (Group.Flags d))

variable {F : Type} {D : Template F}
local notation "d" => D.scheme.d

def preview (D : Template F) (r : D.format.obj) (v : B D.scheme.m) : (Preview D.scheme.d).obj :=
  let walk := Neighborhood.walks 2 (D.nav r) v
  (fun i j => decide (walk i = walk j), fun i => D.flags r (walk i))

def step {V : Type} {n : ℕ} (f : V → B n → V) (v : V) (j : Option (B n)) := j.elim v (f v)

def address {n : ℕ} (i j : Option (B n)) : B (radius n) :=
  (Neighborhood.path_surjective n 2 (i, j, ())).choose

variable [Field F] {T T' : Type} [Fintype T] [Fintype T'] {x y x' y' : Wire} {u u' : ℕ}
  {L : Fringe x y T} {L' : Fringe x' y' T'} {r r' : D.format.obj}
  {G : HostNet F L D.scheme.h u} {G' : HostNet F L' D.scheme.h u'}
  (p : D.Encodes r G) (p' : D.Encodes r' G') (v : G.V) (v' : G'.V)

def hop := step p.post.nav v

theorem follows (i j : Option (B d)) :
    Neighborhood.walks 2 (D.nav r) (p.post.host v) (address i j) =
      p.post.host (hop p (hop p v i) j) := by
  have ht : Neighborhood.path d 2 (address i j) = (i, j, ()) :=
    (Neighborhood.path_surjective d 2 (i, j, ())).choose_spec
  unfold Neighborhood.walks
  rw [ht]
  cases i <;> cases j <;> simp [Neighborhood.run, hop, step, p.host_nav]

structure Agree : Prop where
  names : ∀ i j k l, hop p (hop p v i) j = hop p (hop p v k) l ↔
    hop p' (hop p' v' i) j = hop p' (hop p' v' k) l
  flags : ∀ i, D.flags r (p.post.host (hop p v i)) = D.flags r' (p'.post.host (hop p' v' i))

theorem agree (h : preview D r (p.post.host v) = preview D r' (p'.post.host v')) :
    Agree p p' v v' := by
  constructor
  · intro i j k l
    have he := congrArg (fun t => t.1 (address i j) (address k l)) h
    simpa only [preview, follows, decide_eq_decide, p.post.host.injective.eq_iff, p'.post.host.injective.eq_iff] using he
  · intro i
    have he := congrArg (fun t => t.2 (address i none)) h
    simp only [preview, follows] at he
    exact he

variable {p p' v v'} (h : Agree p p' v v')

include h in
theorem Agree.symm : Agree p' p v' v := ⟨fun i j k l => (h.names i j k l).symm, fun i => (h.flags i).symm⟩

variable (full : D.full = true)

include full in
private theorem links (p : D.Encodes r G) (v w : G.V) :
    w ∈ G.N v ↔ ∃ j, p.post.nav v j = w ∧ (D.flags r (p.post.host v) j).1 = true := by
  have hh := p.edge v w
  simp only [Template.adj, full, ite_true, ← p.host_nav, p.post.host.injective.eq_iff] at hh
  exact hh

include h in
theorem Agree.code (i j l : Option (B d)) :
    (p.fullChart full).label (hop p v i) (hop p (hop p v j) l) =
      (p'.fullChart full).label (hop p' v' i) (hop p' (hop p' v' j) l) :=
  label_eq (h.names i none j l) (fun z => h.names i (some z) j l)

include h full in
theorem Agree.edge (i j l : Option (B d)) :
    hop p (hop p v j) l ∈ G.N (hop p v i) ↔ hop p' (hop p' v' j) l ∈ G'.N (hop p' v' i) := by
  rw [links full p, links full p', h.flags i]
  exact exists_congr fun k => and_congr_left' (h.names i (some k) j l)

include h in
theorem Agree.maps (i : Option (B d)) :
    (p.fullChart full).Maps (p'.fullChart full) (hop p v i) (hop p' v' i) := by
  intro t ht
  obtain ⟨j, rfl, _⟩ := (links full p _ _).mp ht
  exact ⟨_, (h.edge full i i (some j)).mp ht, h.code full i i (some j)⟩

include h in
theorem Agree.pair (i j : Option (B d)) :
    LocalPair (p.fullChart full) (p'.fullChart full) (hop p v i) (hop p v j) (hop p' v' i) (hop p' v' j) :=
  ⟨h.names i none j none, h.edge full i j none, h.code full i j none, h.maps full i, h.symm.maps full i⟩

include h in
theorem Agree.core (i j : Option (B d)) :
    hop p v j ∈ G.C (hop p v i) ↔ hop p' v' j ∈ G'.C (hop p' v' i) := by
  rw [p.core, p'.core, h.flags i]
  apply exists_congr
  intro k
  rw [← p.host_nav, ← p'.host_nav, p.post.host.injective.eq_iff, p'.post.host.injective.eq_iff]
  exact and_congr_left' (h.names i (some k) j none)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail.One -/

/-!
# Receiving origin labels from neighboring hosts

Relay one dictionary and one short mark per span. The upper half
of the hop bank contains the record at the static parent itself.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
open Assembly Coloring
open scoped Classical

variable {F : Type} {S U : Scheme F} {h d e : ℕ}

abbrev source (S : Scheme F) (h d e : ℕ) := S.format.pair (format S h d e)
abbrev bank (S : Scheme F) (h d e : ℕ) := Fmt.bank S.m S.d (rowFormat S h d e)
private abbrev mail (S : Scheme F) (h d e : ℕ) := receipts S S S.d h d e

private def rebank (x : (source S h d e).obj) : (bank S h d e).obj :=
  fun i => ((x.1 i).1, x.2.row i)

private def dispatch (parent : B U.m → B S.m) (x : (bank S h d e).obj × (mail S h d e).obj) :
    (receipts S U (S.d + 1) h d e).obj :=
  fun i j => if hj : j.val < 2 ^ S.d then x.2 (parent i) ⟨j.val, hj⟩ else (x.1 (parent i)).2

def gatherBound (S U : Scheme F) (h d e v n : ℕ) :=
  gatherCost S.m S.d v n + 64 * ((source S h d e).width + (bank S h d e).width +
    (mail S h d e).width + (receipts S U (S.d + 1) h d e).width)

variable [Field F] {I : Type*} {u v n : ℕ} {L : Set (Table F)}

private theorem rebank_net :
    Circuit F (source S h d e) (bank S h d e) rebank
      ((source S h d e).width + 2 * (bank S h d e).width) := by
  let read : (bank S h d e).pins → (source S h d e).pins
    | (i, .inl p) => .inl (i, .inl p)
    | (i, .inr (.inl (j, p))) => .inr (.inl (locate i j, p))
    | (i, .inr (.inr p)) => .inr (.inr (i, p))
  apply Circuit.project read
  rintro x ⟨i, p | ⟨j, p⟩ | p⟩ <;> rfl

private theorem dispatch_net (parent : B U.m → B S.m) :
    Circuit F (.pair (bank S h d e) (mail S h d e)) (receipts S U (S.d + 1) h d e) (dispatch parent)
      ((Format.pair (bank S h d e) (mail S h d e)).width + 2 * (receipts S U (S.d + 1) h d e).width) := by
  let read : (receipts S U (S.d + 1) h d e).pins → (Format.pair (bank S h d e) (mail S h d e)).pins
    | (i, j, p) => if hj : j.val < 2 ^ S.d then .inr (parent i, ⟨j.val, hj⟩, p)
        else .inl (parent i, .inr p)
  apply Circuit.project read
  rintro x ⟨i, j, p⟩
  change dispatch parent x i j p = _
  unfold dispatch read
  dsimp only
  split <;> rfl

theorem gather (hu : 3 ≤ u) (ht : Access F u L (S.m + S.d) v n) (hv : (rowFormat S h d e).width ≤ v)
    (r : I → S.format.obj) (a : I → Record S h d e) (M : I → Move S U (S.d + 1))
    (parent : B U.m → B S.m)
    (hr : ∀ i, Fmt.Reciprocal (.vec S.h (.addr S.ℓ)) (r i))
    (hn : ∀ i, (M i).nav = subroundNav (U := U) parent (r i)) :
    Assembly.Computes F u L (source S h d e) (receipts S U (S.d + 1) h d e) (fun i => (r i, a i))
      (fun i => (M i).received (a i)) (fun _ => 1) (gatherBound S U h d e v n) := by
  let Y (i : I) := rebank (S := S) (r i, a i)
  let A := rowFormat S h d e
  have start := Computes.of_map (L := L) (x := fun i => (r i, a i)) (y := Y)
    (Map.circuit hu (rebank_net (S := S))) (fun _ => rfl)
  have keep := Computes.of_map (L := L) (x := Y) (y := Y)
    (Map.circuit hu (Circuit.id F (bank S h d e))) (fun _ => rfl)
  have send := gather_neighbors A hu ht hv Y hr
  have post := Computes.of_map (L := L) (x := fun i => (Y i, Fmt.gather A (Y i)))
    (y := fun i => (M i).received (a i)) (Map.circuit hu (dispatch_net (U := U) parent)) (by
      intro i
      funext j k
      unfold dispatch Move.received
      rw [hn]
      unfold subroundNav
      split <;> rfl)
  have all := (start.comp (keep.pair hu send)).comp post
  simp only [one_mul] at all
  refine all.mono ?_
  simp only [gatherBound, Format.width_pair]
  omega

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

/-!
# Carrying exterior data through a weighted step

The ordinary transition produces the return pointers. In parallel,
the previous origins are gathered and then compacted using those pointers.
Only the ordinary transition supplies a weight.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
open Assembly Coloring

variable {F : Type} {S U : Scheme F} {k h d e : ℕ}

def carryCost (S U : Scheme F) (k h d d' e : ℕ) (A T : Format) :=
  20 * A.width + 16 * (T.width + (feed S U k h d e).width) + 4 * cost S U k h d d' e

variable [Field F] {I : Type*} {u m n : ℕ} {L : Set (Table F)}
  {A T : Format} {x : I → A.obj} {y : I → T.obj} {w : I → F}

theorem carry (hu : 3 ≤ u) (d' : ℕ) (M : I → Move S U k) (a : I → Record S h d e)
    (commands : Assembly.Computes F u L A (.pair T (controls S U k))
      x (fun i => (y i, (M i).commands)) w m)
    (mail : Assembly.Computes F u L A (receipts S U k h d e)
      x (fun i => (M i).received (a i)) (fun _ => 1) n) :
    Assembly.Computes F u L A (.pair T (format U h d' e))
      x (fun i => (y i, (M i).update d' (a i))) w (m + n + carryCost S U k h d d' e A T) := by
  let C := controls S U k
  let R := receipts S U k h d e
  let X := (T.pair C).pair R
  let Y := T.pair (R.pair C)
  have order : Circuit F X Y (fun z => (z.1.1, z.2, z.1.2)) (X.width + 2 * Y.width) := by
    apply Circuit.project (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)))
    rintro _ (i|i|i) <;> rfl
  obtain ⟨f, hf, he⟩ := execute_net F S U k h d d' e
  have post := Map.circuit (L := L) hu (order.comp ((Circuit.id F T).par hf))
  have run := (commands.pair hu mail).comp (Computes.of_map post
    (y := fun i => (y i, (M i).update d' (a i))) (by intro i; exact congrArg (Prod.mk (y i)) (he (M i) (a i))))
  simp only [mul_one] at run
  refine run.mono ?_
  simp only [carryCost, feed, X, Y, C, R, Format.width_pair]
  omega

theorem propagate {v s : ℕ} (hu : 3 ≤ u) (d' : ℕ)
    (ht : Access F u L (S.m + S.d) v s) (hv : (rowFormat S h d e).width ≤ v)
    (r : I → S.format.obj) (a : I → Record S h d e) (M : I → Move S U (S.d + 1))
    (parent : B U.m → B S.m)
    (hr : ∀ i, Fmt.Reciprocal (.vec S.h (.addr S.ℓ)) (r i))
    (hn : ∀ i, (M i).nav = subroundNav (U := U) parent (r i))
    (commands : Assembly.Computes F u L A (.pair T (controls S U (S.d + 1)))
      x (fun i => (y i, (M i).commands)) w m)
    (read : Assembly.Computes F u L A (source S h d e) x (fun i => (r i, a i)) (fun _ => 1) n) :
    Assembly.Computes F u L A (.pair T (format U h d' e))
      x (fun i => (y i, (M i).update d' (a i))) w
      (m + n + gatherBound S U h d e v s + carryCost S U (S.d + 1) h d d' e A T) := by
  have mail := read.comp (gather hu ht hv r a M parent hr hn)
  simp only [one_mul] at mail
  simpa only [add_assoc] using carry hu d' M a commands mail

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

/-! # A reset gathers origin marks only at the static parent -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
open Assembly Coloring
variable {F : Type} [Field F] {S U : Scheme F} {I : Type*} {h d d' e u m : ℕ}
  {L : Set (Table F)} {A T : Format} {x : I → A.obj} {y : I → T.obj} {w : I → F}

theorem one (hu : 3 ≤ u) (M : I → Move S U 0) (a : I → Record S h d e)
    (parent : B U.m → B S.m) (hp : ∀ i j b, (M i).nav j b = parent j)
    (commands : Assembly.Computes F u L A (.pair T (controls S U 0))
      x (fun i => (y i, (M i).commands)) w m) :
    Assembly.Computes F u L (.pair A (format S h d e)) (.pair T (format U h d' e))
      (fun i => (x i, a i)) (fun i => (y i, (M i).update d' (a i))) w
      (m + 2 * carryCost S U 0 h d d' e (.pair A (format S h d e)) T) := by
  let D := A.pair (format S h d e)
  let R := receipts S U 0 h d e
  let old : I → D.obj := fun i => (x i, a i)
  have read : Circuit F D A Prod.fst (D.width + 2 * A.width) := Circuit.project Sum.inl fun _ _ => rfl
  let f (s : D.obj) : R.obj := fun j _ => s.2.row (parent j)
  let pins : R.pins → D.pins
    | (j, _, .inl (i, b)) => .inr (.inl (locate (parent j) i, b))
    | (j, _, .inr p) => .inr (.inr (parent j, p))
  have send : Circuit F D R f (D.width + 2 * R.width) := by
    apply Circuit.project pins
    rintro b ⟨j, k, i|p⟩ <;> rfl
  have step := (Computes.of_map (x := old) (y := x) (Map.circuit (L := L) hu read)
    (fun _ => rfl)).comp commands
  have mail := Computes.of_map (x := old) (y := fun i => (M i).received (a i))
    (Map.circuit (L := L) hu send) (by
      intro i; funext j k; simp only [f, old, Move.received, hp])
  simp only [one_mul] at step
  refine (carry hu d' M a step mail).mono ?_
  simp only [carryCost, feed, D, R, Format.width_pair]
  omega

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end


