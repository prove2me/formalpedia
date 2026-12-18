-- Prove2me | Definitions.hex_ea.hex_c8.Def_DecompCommonAgency_Bundle
-- name    : DecompCommonAgency_Bundle
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:09.97462+00:00
-- url     : https://prove2.me/theorems/eac88aaa-deaf-583d-b6fa-eb703c9e8d04
-- title:
--   Bundling programs, virtual surplus, and nested/tree menus
-- statement:
--   The competitive-bundling model with at least one good, `(P2-I)`, virtual surplus, `B^2_*`, half-surplus matching, and the nested/tree menu definitions used from Feng (2025).
-- source:
--   arXiv:2604.23971v1, Section 5, pp. 20--23 (PDF 22--25)

import Mathlib

/-! Section 5's duopoly bundling model. -/

namespace DecompCommonAgency

open MeasureTheory Set
open scoped BigOperators

noncomputable section

/-- A bundle of the `r` goods. -/
abbrev Bundle (r : ℕ) := Finset (Fin r)

/-- A bundle-price contract. -/
abbrev Contract (r : ℕ) := Bundle r × ℝ

/-- Primitives of the competitive-bundling application. -/
structure BundlingModel (r : ℕ) where
  goods_nonempty : 0 < r
  lower : ℝ
  upper : ℝ
  lower_le_upper : lower ≤ upper
  pbar : ℝ
  pbar_nonneg : 0 ≤ pbar
  prior : Measure ℝ
  prior_probability : IsProbabilityMeasure prior
  prior_supported : prior (Set.Icc lower upper) = 1
  F : ℝ → ℝ
  density : ℝ → ℝ
  cdf_eq : ∀ t, F t = (prior (Set.Iic t)).toReal
  density_deriv : ∀ t ∈ Set.Icc lower upper, HasDerivAt F (density t) t
  density_continuous : ContinuousOn density (Set.Icc lower upper)
  density_pos : ∀ t ∈ Set.Icc lower upper, 0 < density t
  gross : Bundle r × Bundle r → ℝ → ℝ
  grossDeriv : Bundle r × Bundle r → ℝ → ℝ
  gross_hasDeriv : ∀ q t, t ∈ Set.Icc lower upper →
    HasDerivWithinAt (gross q) (grossDeriv q t) (Set.Icc lower upper) t

/-- Feasible contract prices lie in `[0,pbar]`. -/
def ValidContract {r : ℕ} (B : BundlingModel r) (c : Contract r) : Prop :=
  c.2 ∈ Set.Icc 0 B.pbar

/-- Consumer utility from a pair of contracts. -/
def bundleNetUtility {r : ℕ} (B : BundlingModel r)
    (c1 c2 : Contract r) (t : ℝ) : ℝ :=
  B.gross (c1.1, c2.1) t - c1.2 - c2.2

/-- A nonempty finite menu of valid bundle-price contracts. -/
def IsBundleMenu {r : ℕ} (B : BundlingModel r) (M : Finset (Contract r)) : Prop :=
  M.Nonempty ∧ ∀ c ∈ M, ValidContract B c

/-- The attained indirect value of a contract against a rival finite menu. -/
def IsBundleIndirectValue {r : ℕ} (B : BundlingModel r) (firm : Fin 2)
    (rival : Finset (Contract r)) (c : Contract r) (t value : ℝ) : Prop :=
  ∃ d ∈ rival,
    bundleNetUtility B (if firm = 0 then c else d) (if firm = 0 then d else c) t = value ∧
    ∀ d' ∈ rival,
      bundleNetUtility B (if firm = 0 then c else d') (if firm = 0 then d' else c) t ≤ value

/-- A direct mechanism for `(P2-I)`: quit or a valid bundle-price contract. -/
def BundlingMechanism {r : ℕ} (B : BundlingModel r) (φ : ℝ → Option (Contract r)) : Prop :=
  ∀ t ∈ Set.Icc B.lower B.upper, ∀ c, φ t = some c → ValidContract B c

/-- IC and intrinsic participation for a bundling mechanism. -/
def BundlingICIR {r : ℕ} (B : BundlingModel r) (firm : Fin 2)
    (rival : Finset (Contract r)) (φ : ℝ → Option (Contract r)) : Prop :=
  ∀ t ∈ Set.Icc B.lower B.upper, ∀ t' ∈ Set.Icc B.lower B.upper,
    ∃ vTruth vDeviation,
      (match φ t with
        | none => vTruth = 0
        | some c => IsBundleIndirectValue B firm rival c t vTruth) ∧
      (match φ t' with
        | none => vDeviation = 0
        | some c => IsBundleIndirectValue B firm rival c t vDeviation) ∧
      0 ≤ vTruth ∧ vDeviation ≤ vTruth

/-- Revenue from a bundling direct mechanism. -/
def contractRevenue {r : ℕ} : Option (Contract r) → ℝ
  | none => 0
  | some c => c.2

noncomputable def bundlingRevenue {r : ℕ} (B : BundlingModel r)
    (φ : ℝ → Option (Contract r)) : ℝ :=
  ∫ t, contractRevenue (φ t) ∂B.prior

/-- A solution of the revenue-maximizing `(P2-I)` program. -/
def BundlingP2IOptimal {r : ℕ} (B : BundlingModel r) (firm : Fin 2)
    (rival : Finset (Contract r)) (φ : ℝ → Option (Contract r)) : Prop :=
  BundlingMechanism B φ ∧ BundlingICIR B firm rival φ ∧
  Integrable (fun t => contractRevenue (φ t)) B.prior ∧
  ∀ ψ : ℝ → Option (Contract r),
    BundlingMechanism B ψ → BundlingICIR B firm rival ψ →
    Integrable (fun t => contractRevenue (ψ t)) B.prior →
    bundlingRevenue B ψ ≤ bundlingRevenue B φ

/-- The non-quit range on the type interval. -/
def bundlingRange {r : ℕ} (B : BundlingModel r)
    (φ : ℝ → Option (Contract r)) : Set (Contract r) :=
  {c | ∃ t ∈ Set.Icc B.lower B.upper, φ t = some c}

/-- `(UPR-I)` in the bundling model. -/
def BundlingUPRI {r : ℕ} (B : BundlingModel r)
    (φ1 φ2 : ℝ → Option (Contract r)) : Prop :=
  ∀ t ∈ Set.Icc B.lower B.upper,
    ((∃ c1 ∈ bundlingRange B φ1, ∃ c2 ∈ bundlingRange B φ2,
        (∀ d1 ∈ bundlingRange B φ1, ∀ d2 ∈ bundlingRange B φ2,
          bundleNetUtility B d1 d2 t ≤ bundleNetUtility B c1 c2 t) ∧
        bundleNetUtility B c1 c2 t < 0) ∧ φ1 t = none ∧ φ2 t = none) ∨
    (∃ c1 ∈ bundlingRange B φ1, ∃ c2 ∈ bundlingRange B φ2,
      0 ≤ bundleNetUtility B c1 c2 t ∧
      (∀ d1 ∈ bundlingRange B φ1, ∀ d2 ∈ bundlingRange B φ2,
        bundleNetUtility B d1 d2 t ≤ bundleNetUtility B c1 c2 t) ∧
      contractRevenue (φ1 t) = c1.2 ∧ contractRevenue (φ2 t) = c2.2)

/-- Definition 3 read with `(P2-I)`, `(UPR-I)`, and non-quit ranges. -/
def IsBundlingP2IInduced {r : ℕ} (B : BundlingModel r)
    (M1 M2 : Finset (Contract r)) : Prop :=
  IsBundleMenu B M1 ∧ IsBundleMenu B M2 ∧
  ∃ φ1 φ2 : ℝ → Option (Contract r),
    BundlingP2IOptimal B 0 M2 φ1 ∧ BundlingP2IOptimal B 1 M1 φ2 ∧
    BundlingUPRI B φ1 φ2 ∧
    bundlingRange B φ1 = (M1 : Set (Contract r)) ∧
    bundlingRange B φ2 = (M2 : Set (Contract r))

/-- Virtual surplus of a bundle pair. -/
def virtualSurplus {r : ℕ} (B : BundlingModel r)
    (q : Bundle r × Bundle r) (t : ℝ) : ℝ :=
  B.gross q t - (1 - B.F t) / B.density t * B.grossDeriv q t

/-- `B²_*`: pairs maximizing gross utility and virtual surplus at every type. -/
def B2Star {r : ℕ} (B : BundlingModel r) : Set (Bundle r × Bundle r) :=
  {q | ∀ t ∈ Set.Icc B.lower B.upper,
    (∀ q', B.gross q' t ≤ B.gross q t) ∧
    (∀ q', virtualSurplus B q' t ≤ virtualSurplus B q t)}

/-- An attained maximum of gross utility over all bundle pairs. -/
def IsGrossMaximum {r : ℕ} (B : BundlingModel r) (t G : ℝ) : Prop :=
  ∃ q, B.gross q t = G ∧ ∀ q', B.gross q' t ≤ G

/-- An attained maximum of virtual surplus over all bundle pairs. -/
def IsVirtualMaximum {r : ℕ} (B : BundlingModel r) (t W : ℝ) : Prop :=
  ∃ q, virtualSurplus B q t = W ∧ ∀ q', virtualSurplus B q' t ≤ W

/-- Condition (2) of Proposition 8, including cross-matching and the common half-surplus price. -/
def CrossMatchedAtPrice {r : ℕ} (B : BundlingModel r)
    (M1 M2 : Finset (Contract r)) (G : ℝ) : Prop :=
  (∀ c1 ∈ M1, ∃ c2 ∈ M2, (c1.1, c2.1) ∈ B2Star B) ∧
  (∀ c2 ∈ M2, ∃ c1 ∈ M1, (c1.1, c2.1) ∈ B2Star B) ∧
  (∀ c1 ∈ M1, c1.2 = G / 2) ∧ (∀ c2 ∈ M2, c2.2 = G / 2)

/-- Every bundle has a partner in `B²_*`, the extra hypothesis for Proposition 8's converse. -/
def EveryBundlePaired {r : ℕ} (B : BundlingModel r) : Prop :=
  ∀ b : Bundle r, ∃ b', (b, b') ∈ B2Star B

/-- Condition (2) modulo exactly the null-set price exception identified in footnote 15.
Cross-matching still applies to every menu item; only the price of an item selected on a null
set may differ from the common half-surplus price. -/
def CrossMatchedAtPriceModuloNull {r : ℕ} (B : BundlingModel r)
    (M1 M2 : Finset (Contract r)) (φ1 φ2 : ℝ → Option (Contract r)) (G : ℝ) : Prop :=
  (∀ c1 ∈ M1, ∃ c2 ∈ M2, (c1.1, c2.1) ∈ B2Star B) ∧
  (∀ c2 ∈ M2, ∃ c1 ∈ M1, (c1.1, c2.1) ∈ B2Star B) ∧
  (∀ c1 ∈ M1,
    0 < B.prior {t | t ∈ Set.Icc B.lower B.upper ∧ φ1 t = some c1} → c1.2 = G / 2) ∧
  (∀ c2 ∈ M2,
    0 < B.prior {t | t ∈ Set.Icc B.lower B.upper ∧ φ2 t = some c2} → c2.2 = G / 2)

/-- A pair of mechanisms witnessing that a bundling menu profile is `(P2-I)`-induced. -/
def IsBundlingInducingPair {r : ℕ} (B : BundlingModel r)
    (M1 M2 : Finset (Contract r)) (φ1 φ2 : ℝ → Option (Contract r)) : Prop :=
  BundlingP2IOptimal B 0 M2 φ1 ∧ BundlingP2IOptimal B 1 M1 φ2 ∧
  BundlingUPRI B φ1 φ2 ∧ bundlingRange B φ1 = (M1 : Set (Contract r)) ∧
  bundlingRange B φ2 = (M2 : Set (Contract r))

/-- A finite menu is nested iff its bundles are totally ordered by inclusion. -/
def IsNestedMenu {r : ℕ} (S : Finset (Bundle r)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ⊆ b ∨ b ⊆ a

/-- Feng (2025), Definition 4. -/
def IsTreeMenu {r : ℕ} (S : Finset (Bundle r)) : Prop :=
  (∃ root ∈ S, root.Nonempty ∧ ∀ b ∈ S, b.Nonempty → root ⊆ b) ∧
  ∃ a ∈ S, ∃ b ∈ S, ¬a ⊆ b ∧ ¬b ⊆ a

/-- A finite menu is nested or a Feng tree with the specified root.  A nested menu may have
the empty bundle as its least element; a Feng-tree root is nonempty by Definition 4. -/
def IsNestedOrTreeRooted {r : ℕ} (S : Finset (Bundle r)) (root : Bundle r) : Prop :=
  (IsNestedMenu S ∧ root ∈ S ∧ ∀ b ∈ S, root ⊆ b) ∨
  (IsTreeMenu S ∧ root ∈ S ∧ root.Nonempty ∧
    ∀ b ∈ S, b.Nonempty → root ⊆ b)

/-- Complement in the grand bundle. -/
def bundleComplement {r : ℕ} (b : Bundle r) : Bundle r := bᶜ

/-- Virtual surplus extended linearly to lotteries over bundles. -/
noncomputable def mixedVirtualSurplus {r : ℕ} (B : BundlingModel r)
    (base : Bundle r) (a : Measure (Bundle r)) (t : ℝ) : ℝ :=
  ∫ b, virtualSurplus B (base, b) t ∂a

/-- MD-star plus the additional monotonicity clause from footnote 10. -/
def MDStar {r : ℕ} (B : BundlingModel r) (base : Bundle r) : Prop :=
  (∀ a a' : Measure (Bundle r), IsProbabilityMeasure a → IsProbabilityMeasure a' →
    MonotoneOn (fun t => mixedVirtualSurplus B base a t - mixedVirtualSurplus B base a' t)
      (Set.Icc B.lower B.upper)) ∧
  ∀ a : Measure (Bundle r), IsProbabilityMeasure a →
    MonotoneOn (fun t => mixedVirtualSurplus B base a t) (Set.Icc B.lower B.upper)

/-- Partition symmetry from Proposition 9. -/
def PartitionSymmetric {r : ℕ} (B : BundlingModel r) : Prop :=
  ∀ b1 b2 b1' b2' : Bundle r,
    b1 ∪ b2 = Finset.univ → b1' ∪ b2' = Finset.univ →
    b1 ∩ b2 = ∅ → b1' ∩ b2' = ∅ →
    ∀ t ∈ Set.Icc B.lower B.upper, B.gross (b1, b2) t = B.gross (b1', b2') t

/-- Prices of a finite upgrade menu have the specified attained minimum. -/
def HasMinimumPrice {r : ℕ} (M : Finset (Contract r)) (p : ℝ) : Prop :=
  (∃ c ∈ M, c.2 = p) ∧ ∀ c ∈ M, p ≤ c.2

end

end DecompCommonAgency


