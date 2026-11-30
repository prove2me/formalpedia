-- Prove2me | Definitions.hex_6c.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_GenusOneModelExistsLattice
-- name    : Formalism_LocalToGlobal_InertKernelTheory_GenusOneModelExistsLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:44:04.272312+00:00
-- url     : https://prove2.me/theorems/6c1491d8-9de7-56a4-977b-f0fc1aa5525a
-- title:
--   Genus One Model Exists Lattice
-- statement:
--   Definitions and structural lemmas for Genus One Model Exists Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/GenusOneModelExistsLattice.lean

import Definitions.hex_e8.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementBe
import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsSigma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.KerInert
open Formalism.MainNotions.GL3Theta Formalism.L2.G.Pend
def GenusOneModelExists : Prop :=
  ∀ (D : Formalism.BasicNotions.D7) (cc : Ideal (NumberField.RingOfIntegers D.host.K)) (δ : ℂ),
    Formalism.MainNotions.TaylorLogMetric.IsCurveIdeal D cc → Formalism.MainNotions.TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ →
    ∀ (p : ℕ) [Fact p.Prime], Nat.Coprime (Ideal.absNorm cc) p → 5 ≤ p → InertK D p →
    ∀ lam : Formalism.MainNotions.TaylorLogMetric.Qbar →+* ℂ_[p],
      ∃ g : G1 p, g.lam = lam ∧ At D cc δ g ∧ ModelOverW g.lam g.abelian₂ g.C ∧ LTIso g
def GenusOneModelExistsLattice : Prop :=
  ∀ (D : Formalism.BasicNotions.D7) (cc : Ideal (NumberField.RingOfIntegers D.host.K)) (δ : ℂ),
    Formalism.MainNotions.TaylorLogMetric.IsCurveIdeal D cc → Formalism.MainNotions.TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ →
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → InertK D p →
    ∀ lam : Formalism.MainNotions.TaylorLogMetric.Qbar →+* ℂ_[p],
      ∃ (cc' : Ideal (NumberField.RingOfIntegers D.host.K)) (δ' : ℂ) (g : G1 p),
        Formalism.MainNotions.TaylorLogMetric.IsCurveIdeal D cc' ∧ Formalism.MainNotions.TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc' δ' ∧
        Formalism.MainNotions.TaylorLogMetric.lamOf D cc' δ' = Formalism.MainNotions.TaylorLogMetric.lamOf D cc δ ∧
        g.lam = lam ∧ At D cc' δ' g ∧ ModelOverW g.lam g.abelian₂ g.C ∧ LTIso g
def GenusOneLubinTateModelExists : Prop :=
  ∀ (D : Formalism.BasicNotions.D7) (cc : Ideal (NumberField.RingOfIntegers D.host.K)) (δ : ℂ),
    Formalism.MainNotions.TaylorLogMetric.IsCurveIdeal D cc → Formalism.MainNotions.TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ →
    ∀ (p : ℕ) [Fact p.Prime], Nat.Coprime (Ideal.absNorm cc) p → 5 ≤ p → InertK D p →
    ∀ lam : Formalism.MainNotions.TaylorLogMetric.Qbar →+* ℂ_[p], beW D →
      ∃ (g : G1 p) (_ : LTIso g), g.lam = lam ∧
        At D cc δ g ∧ 5 ≤ p ∧ InertK D p ∧ ModelOverW g.lam g.abelian₂ g.C ∧ BeWAt D g
def CurveDatumEx : Prop :=
  ∀ D : Formalism.BasicNotions.D7, ∃ (cc : Ideal (NumberField.RingOfIntegers D.host.K)) (δ : ℂ),
    Formalism.MainNotions.TaylorLogMetric.IsCurveIdeal D cc ∧ Formalism.MainNotions.TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ ∧ ∀ p : ℕ, Nat.Coprime (Ideal.absNorm cc) p
end Formalism.L2.KerInert


