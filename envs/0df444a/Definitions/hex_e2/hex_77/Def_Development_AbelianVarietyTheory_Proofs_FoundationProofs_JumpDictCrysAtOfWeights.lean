-- Prove2me | Definitions.hex_e2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JumpDictCrysAtOfWeights
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_JumpDictCrysAtOfWeights
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T07:11:36.455924+00:00
-- url     : https://prove2.me/theorems/e277b620-b728-52e8-a89c-ed20b7e8887e
-- title:
--   Jump Dict Crys At Of Weights
-- statement:
--   Definitions and structural lemmas for Jump Dict Crys At Of Weights, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JumpDictCrysAtOfWeights.lean

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_04.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_JumpDictionary
import Definitions.hex_0c.hex_6b.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PrimeTypeRows
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_00.hex_87.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistedGLEmbedding
import Definitions.hex_39.hex_f4.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DeterminantInTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary
namespace GlobalTheory.JumpDictionaryFoundation
section Emb
variable (D : D7)
end Emb
section Frob
variable {R : Ranks} (H : Host R)
variable {H} {what₂ : Rows.Data R} (N : NData R H what₂)
end Frob
variable (D : D7)
def AlgebraicCharacter_at : Prop :=
  ∀ (i : D.nd.Loc) (π : D.naut.CG 1) (s : ℝ) (z : (D.host.E →+* ℂ) → ℤ),
    (∀ φ, (D.naut.infG π φ).map (· + (s : ℂ)) = {(z φ : ℂ)}) →
    ∃ r : GE D.nd →* GL (Fin 1) (Qbar (D.nd.l i)),
      Continuous (fun g => ((r g : GL (Fin 1) (Qbar (D.nd.l i))) : Matrix (Fin 1) (Fin 1) (Qbar (D.nd.l i)))) ∧
      (∀ w : PlE D.host, w ∉ placesOver D.host.E (D.nd.l i) → D.naut.unr (D.naut.locG π w) →
        ∀ (B : ValuationSubring D.nd.Om) (σ : GE D.nd), IsPlaceOver (F := D.host.E) B w →
          IsFrob (F := D.host.E) B (normV w) σ →
          D.naut.frobEig (D.naut.lpTw (D.naut.locG π w) s) =
            {D.naut.iotaQC i (((r σ : GL (Fin 1) (Qbar (D.nd.l i))) :
              Matrix (Fin 1) (Fin 1) (Qbar (D.nd.l i))) 0 0)}) ∧
      (∀ w ∈ placesOver D.host.E (D.nd.l i), D.naut.IsdRW i r w) ∧
      ∀ τ : D.host.E →+* Qbar (D.nd.l i),
        D.naut.jumpsW i r τ = {-z ((D.naut.iotaQC i).toRingHom.comp τ)}
section Local
variable (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
def globEmb (τ : LocEmb D i w hw) : D.host.E →+* Qbar (D.nd.l i) :=
  (D.nbr i w hw).LL.1.val.toRingHom.comp (τ.toRingHom.comp (Br.cEw D.nbr i w hw))
end Local
section Block
variable (i : D.nd.Loc)
def blockExp (k : ℕ) : ℝ := ((D.R.t : ℝ) - 1) / 2 + (1 - (D.R.nV : ℝ)) / 2 + -((k : ℝ) - 1)
end Block
def firstJump (i : D.nd.Loc) (ρ : D.what₂.Tau) (b : Bool) : ℚ :=
  (if b then -1 else 1) * ((D.hc ρ).e (liftIdx D i) + 1 / 2) + (D.R.r : ℚ) / 2
open Classical in

def shift (φ : D.host.E →+* ℂ) : ℤ :=
  if ∃ ρ, φ = embOver D ρ false then (D.R.nV / 2 : ℕ) else ((D.R.nV / 2 : ℕ) : ℤ) - 1
def InputsF {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∀ x, Fm.x1 < x → ∀ a : Fm.Ix x, WeightParam (Fm.D x a) ∧ BlockCharParam (Fm.D x a) ∧
    GlobalTheory.IndefiniteRowSideFullHecke.PrimeTypeWeightPartitions.Explicit_at (Fm.D x a) ∧ AlgebraicCharacter_at (Fm.D x a) ∧
    GlobalTheory.IndefiniteRowSideFullHecke.BlockRepresentationsSemisimple.Complement_at (Fm.D x a)
end GlobalTheory.JumpDictionaryFoundation
end


