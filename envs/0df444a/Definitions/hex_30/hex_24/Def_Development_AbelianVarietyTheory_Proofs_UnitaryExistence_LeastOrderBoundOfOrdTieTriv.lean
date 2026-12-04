-- Prove2me | Definitions.hex_30.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LeastOrderBoundOfOrdTieTriv
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LeastOrderBoundOfOrdTieTriv
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T18:27:13.909003+00:00
-- url     : https://prove2.me/theorems/30246cc3-5ac9-5776-ae34-cad6cf9174db
-- title:
--   Least Order Bound Of Ord Tie Triv
-- statement:
--   Definitions and structural lemmas for Least Order Bound Of Ord Tie Triv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/LeastOrderBoundOfOrdTieTriv.lean

import Mathlib
import Definitions.hex_03.hex_9c.Def_Formalism_LocalToGlobal_ProjectiveLattices_HeightF1OfData
import Definitions.hex_77.hex_39.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_AgreementOfOrders
import Definitions.hex_7a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIdempotentSectionFamily
import Definitions.hex_65.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FnFGFnTrdeg
import Definitions.hex_0b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FiniteSupportAdmissible
import Definitions.hex_10.hex_09.Def_ReciprocityTheory_SemistableReduction_AlgAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TrivOrderTieCompare
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.T0
  Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.AgreementOfOrders
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
def ReadsOrders (h : GenFrEx Xo c) (Z : Comp Xo c) (ord : WTZ E → AC Z → ℤ) (q : QPt Xo c) : Prop :=
  (∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (f : Rul Xo c), f ∈ sec Xo c a n → evC h Z f ≠ 0 →
    (((ord (wtZ a n) (valC h a n f Z) : ℤ) : ℝ) : EReal) = ordQ Xo c q f) ∧
  ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (f : Rul Xo c), f ∈ sec Xo c a n → evC h Z f = 0 → ordQ Xo c q f = ⊤
def TieOver (h : GenFrEx Xo c) (δ : ∀ Z : Comp Xo c, AddValuation (Om Z) (WithTop ℤ) → Ix Dw → ℤ)
    (P : ∀ Z : Comp Xo c, AddValuation (Om Z) (WithTop ℤ) → Prop) : Prop :=
  ∀ (Z : Comp Xo c) (v : AddValuation (Om Z) (WithTop ℤ)), P Z v → IsTrivOn c.F v →
    ∃ q : QPt Xo c, ReadsOrders h Z (ordC (δ Z v) v) q
variable [Fintype (Comp Xo c)]
abbrev CompData (Xo : Moduli Dw l) (c : Coeff l) [Fintype (Comp Xo c)] : Type :=
  Data c.F (Comp Xo c) (fun Z => Om Z) (WTZ E) (fun Z => AC Z)
def HasOrders (d : CompData Xo c) (δ : ∀ Z : Comp Xo c, AddValuation (Om Z) (WithTop ℤ) → Ix Dw → ℤ) : Prop :=
  ∀ Z v, d.ord Z v = ordC (δ Z v) v
def dataWith (ord : ∀ Z : Comp Xo c, AddValuation (Om Z) (WithTop ℤ) → WTZ E → AC Z → ℤ) (D N : ℕ)
    (w : Fin (N + 1) → ∀ Z : Comp Xo c, AC Z) : CompData Xo c where
  D := D
  N := N
  T := 0
  i := 0
  g0 := 0
  cc := 0
  wL := 0
  wF := 0
  wde := 0
  ord := ord
  nrm _ _ _ _ := 0
  M := ⊥
  WW := ⊥
  Thp := ⊥
  Th0 := ⊥
  Thk := ⊥
  w := w
  jc _ := 0
  np := 0
  thp := Fin.elim0
  n0 := 0
  th0 := Fin.elim0
  nk := 0
  thk := Fin.elim0
  et := 0
  ta1 := 0
  ta2 := 0
  nu _ := 0
  ip _ _ _ := 0
  wsize _ := 0
  DF := 0
  PN := 0
  PQ := 0
  tableDegreeThreeBase := 0
  PP0' := 0
  Pd := 0
  Gc := 0
  PI4 := 0
  Pet := 0
  tableLineDegreeFive := 0
  tableLineDegreeTwo := 0
  Prw := 0
  PO := 0
  f := 0
  r := 0
section Concrete
variable (h : GenFrEx Xo c)
    (δ : ∀ Z : Comp Xo c, AddValuation (Om Z) (WithTop ℤ) → Ix Dw → ℤ)
    (fn : ∀ σ : c.F →+* ℂ, FrPt Xo c (CAt σ) → Ix Dw → ℝ)
    (yP : ∀ Z : Comp Xo c, ∀ P : Om Z →+* ℂ, FrPt Xo c (CAt (sgOf P)))
    (Dd N T i g0 : ℕ) (cc : ℝ) (uL uF uka ude uet uta1 uta2 : WtR E)
    (wR : Fin (N + 1) → Rul Xo c) (jc : Comp Xo c → Fin (N + 1))
    (np : ℕ) (thpR : Fin np → Rul Xo c) (n0 : ℕ) (th0R : Fin n0 → Rul Xo c) (uF0 : WtR E)
    (nk : ℕ) (thkR : Fin nk → Rul Xo c) (MR : Set (Rul Xo c)) (etR ta1R ta2R : Rul Xo c)
    (nu : IsDedekindDomain.HeightOneSpectrum (𝓞 c.F) → ℝ)
    (ip : (c.F →+* ℂ) → (∀ Z : Comp Xo c, AC Z) → (∀ Z : Comp Xo c, AC Z) → ℂ)
    (wsize : WTZ E → ℝ) (DF PN PQ tableDegreeThreeBase PP0' Pd Gc PI4 Pet tableLineDegreeFive tableLineDegreeTwo Prw PO f r : ℝ)
end Concrete
end GlobalTheory.TrivOrderTieCompare


