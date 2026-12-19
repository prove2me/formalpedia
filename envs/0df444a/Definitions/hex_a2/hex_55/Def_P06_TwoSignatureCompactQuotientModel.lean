-- Prove2me | Definitions.hex_a2.hex_55.Def_P06_TwoSignatureCompactQuotientModel
-- name    : P06_TwoSignatureCompactQuotientModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T19:06:32.132903+00:00
-- url     : https://prove2.me/theorems/a255fbf4-790b-5a1a-ab16-7a2db34d6711
-- title:
--   Explicit two-signature quotient and compact IPS model
-- statement:
--   A noncomputably enumerated unit-and-binary CNF from forbidden unary and pair signature classes, with clause occurrences and the published arithmetic DAG semantics.
-- source:
--   Enumerate the finite forbidden unary and pair classes into an explicit CNF, prove satisfaction equivalence, and combine the public two-signature quotient equivalence and public compact 2-CNF IPS theorem.

import Definitions.hex_9f.hex_9f.Def_P06_TwoSignatureQuotientModel
import Definitions.hex_2f.hex_c0.Def_P06_TwoSatCompactIPSModel

noncomputable section
open scoped Classical
open BalancedImplicationsLinearMass

namespace ExplicitSignatureQuotient
abbrev PairIndex (n : ℕ) := (Fin n × Bool) × (Fin n × Bool)

def unaryClause {n : ℕ} (p : Fin n × Bool) : Finset (TwoSatImplicationPaths.Literal n) :=
  {(p.1, !p.2)}

def pairClause {n : ℕ} (p : PairIndex n) : Finset (TwoSatImplicationPaths.Literal n) :=
  {(p.1.1, !p.1.2), (p.2.1, !p.2.2)}

noncomputable def forbiddenFormula {n : ℕ} (U : Fin n → Bool → Prop)
    (B : Fin n → Bool → Fin n → Bool → Prop) : TwoSatImplicationPaths.Formula n :=
  ((Finset.univ.filter fun p : Fin n × Bool => U p.1 p.2).toList.map unaryClause) ++
  ((Finset.univ.filter fun p : PairIndex n => B p.1.1 p.1.2 p.2.1 p.2.2).toList.map pairClause)


noncomputable def quotientFormula {V I : Type*} [Fintype I]
    (h : List (TwoSignatureReduction.Literal V × TwoSignatureReduction.Literal V))
    (wide : I → List (TwoSignatureReduction.Literal V))
    (code : I → TwoSignatureReduction.Literal V → Bool) :
    TwoSatImplicationPaths.Formula (Fintype.card I) :=
  let e := Fintype.equivFin I
  forbiddenFormula
    (fun k b => TwoSignatureReduction.UnaryClassForbidden h wide code (e.symm k) b)
    (fun k b l d => e.symm k ≠ e.symm l ∧
      TwoSignatureReduction.PairClassForbidden h wide code (e.symm k) (e.symm l) b d)


def Statement : Prop :=
  ∃ C : ℕ, ∀ {V I : Type*} [Fintype I] [DecidableEq V]
    (h : List (TwoSignatureReduction.Literal V × TwoSignatureReduction.Literal V))
    (wide : I → List (TwoSignatureReduction.Literal V))
    (hbase : ∃ x : V → Bool, TwoSignatureReduction.BinaryCoreSat h x)
    (code : I → TwoSignatureReduction.Literal V → Bool),
    TwoSignatureReduction.SignatureFaithfulCode h wide code →
    (TwoSignatureReduction.WideFormulaSat h wide ↔
      ∃ a, TwoSatImplicationPaths.IsSatisfying (quotientFormula h wide code) a) ∧
    (¬ TwoSignatureReduction.WideFormulaSat h wide →
      ∃ c : ArithmeticCircuit (Fintype.card I) (quotientFormula h wide code).length,
        IsPlaceholderLinearIPSCertificate
          (TwoSatIndexedBridge.indexedFormula (quotientFormula h wide code))
          (sourceDegreeBound (2 * Fintype.card I)) c.output ∧
        c.gateCount ≤ C * (Fintype.card I + 1))

end ExplicitSignatureQuotient


