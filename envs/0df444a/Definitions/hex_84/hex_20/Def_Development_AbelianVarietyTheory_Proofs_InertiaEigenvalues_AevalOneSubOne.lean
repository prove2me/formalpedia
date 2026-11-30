-- Prove2me | Definitions.hex_84.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalOneSubOne
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalOneSubOne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:08:26.291002+00:00
-- url     : https://prove2.me/theorems/842051ea-4974-5b39-bd98-3003f85f157e
-- title:
--   Aeval One Sub One
-- statement:
--   Definitions and structural lemmas for Aeval One Sub One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AevalOneSubOne.lean

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSpanMatrixEqValDet
import Definitions.hex_61.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubgroupIsUnit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b1.hex_a1.Thm_GlobalTheory_TwistDet_IsSub_erase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
namespace GlobalTheory.TwistDet
def polyMat {O S : Type} [CommRing O] [CommRing S] {n : ℕ} (r : ℕ) (t : ℕ → Matrix (Fin n) (Fin n) O) (f : O →+* S)
    (y : S) : Matrix (Fin n) (Fin n) S :=
  1 + ∑ m ∈ Finset.Icc 1 r, y ^ m • (t m).map f
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  {Y : NExp D.R D.host D.what₂ D.LL0 N X} {i : X.Tw} {j : ℕ} {b : Bool} {n : ℕ}
def hcoef (i : X.Tw) (P : PlE D.host) (m : ℕ) : X.O i := (-1) ^ m * ((normV P : ℕ) : X.O i) ^ (m * (m - 1) / 2)
def Coord (A : Module.End (X.O i) (Y.Fm i j b)) (bs : Fin n → Y.Fm i j b) (e : Fin n → Y.Dat i j b) (x : X.O i)
    (Q : Finset (PlE D.host)) (M k : ℕ) (χ : Multiplicative (DelQM D.host (X.l i) Q M) →* (X.Ok i k)ˣ)
    (m : Matrix (Fin n) (Fin n) (X.Ok i k)) : Prop :=
  ∀ a, algebraMap (X.O i) (X.Ok i k) x • A.baseChange (X.Ok i k) (specU Y i j b Q M k χ (Y.thU i j b Q M (e a))) =
    ∑ c, m c a • (1 : X.Ok i k) ⊗ₜ[X.O i] bs c
variable {A : Module.End (X.O i) (Y.Fm i j b)} {bs : Fin n → Y.Fm i j b} {e : Fin n → Y.Dat i j b} {x : X.O i}
open Classical in

def Rel (Y : NExp D.R D.host D.what₂ D.LL0 N X) (i : X.Tw) (j : ℕ) (b : Bool) (ch : Set (PlE D.host)) (sg : Bool) : Prop :=
  ∀ (M : ℕ) d (Q : Finset (PlE D.host)) (a : Y.Dat i j b), IsCoord Y i M d → QOk X i Q →
    ClsQ (D := D) Q → Disjoint Q (Y.lev i j b a) →
    (∀ P ∈ Q, GoodChar X i M P (d P) ∧ normV P % (2 * X.l i ^ M) = 1) →
    ∀ (P Pb : PlE D.host), P ∈ Q → Pb ∈ Q → P ≠ Pb → IsConjPl D.host P Pb → P ∈ ch →
    ∀ (k : ℕ) (χ : Multiplicative (DelQM D.host (X.l i) Q M) →* (X.Ok i k)ˣ)
      (χ' : Multiplicative (DelQM D.host (X.l i) ((Q.erase P).erase Pb) M) →* (X.Ok i k)ˣ),
      (∀ x : DelQM D.host (X.l i) Q M, χ (Multiplicative.ofAdd x) = χ' (Multiplicative.ofAdd fun v =>
        x ⟨v.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase v.2)⟩)) →
      ∀ σ : GE N, IsFrob (N.plOm.1 P) (normV P) σ →
        specU Y i j b Q M k χ (Y.thU i j b Q M a) =
          PqF Y i j b k P ((psiAt sg χ' (Y.delU i ((Q.erase P).erase Pb) M σ) : (X.Ok i k)ˣ) : X.Ok i k)
            (specU Y i j b ((Q.erase P).erase Pb) M k χ' (Y.thU i j b ((Q.erase P).erase Pb) M a))
def sgnProd {ι B : Type} [Fintype ι] [CommGroup B] {n : ℕ} (sg : Bool) (u : ι → B) (x : ι → ZMod n) : B :=
  if sg then ∏ q, u q ^ (x q).val else (∏ q, u q ^ (x q).val)⁻¹
end GlobalTheory.TwistDet
end


