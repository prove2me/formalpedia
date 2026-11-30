-- Prove2me | Definitions.hex_c9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingClassHost
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingClassHost
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T09:17:21.719127+00:00
-- url     : https://prove2.me/theorems/c99810ce-380b-4157-ad78-1ba835cb8cfb
-- title:
--   Exists Ring Class Host
-- statement:
--   Definitions and structural lemmas for Exists Ring Class Host, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRingClassHost.lean

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions GlobalTheory.HeckeGal Filter Topology
namespace GlobalTheory.RingCls
section Idelic
variable {E : Type} [Field E] [NumberField E]
variable {B : Type} [CommGroup B]
def red (v : HeightOneSpectrum (𝓞 E)) : unitIdl E →* IsLocalRing.ResidueField (v.adicCompletionIntegers E) where
  toFun a := IsLocalRing.residue _ ⟨((a : Ideles E) : AdeleRing (𝓞 E) E).2 v, (a.2 v).le⟩
  map_one' := map_one (IsLocalRing.residue _)
  map_mul' a b := by
    rw [← map_mul]
    exact congrArg _ (Subtype.ext rfl)
end Idelic
section Galois
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
def IsRingKer (c : Ω ≃+* Ω) (l : ℕ) (Q : Finset (HeightOneSpectrum (𝓞 E))) (K : Subgroup (G E Ω)) : Prop :=
  ∃ (B : Type) (_ : CommGroup B) (_ : Finite B) (φ : G E Ω →* B), (∀ x : B, ∃ n : ℕ, x ^ (l ^ n) = 1) ∧
    IsOpen (φ.ker : Set (G E Ω)) ∧ AntiHom c φ ∧
    (∀ v, v ∉ Q ∨ v ∈ placesOver E l → ∀ A : ValuationSubring Ω, IsPlaceOver A v → ∀ σ ∈ Ine (F := E) A, φ σ = 1) ∧
    φ.ker = K
def ringKer (c : Ω ≃+* Ω) (l : ℕ) (Q : Finset (HeightOneSpectrum (𝓞 E))) : Subgroup (G E Ω) :=
  sInf {K | IsRingKer c l Q K}
variable (c : Ω ≃+* Ω) (l : ℕ) (Q : Finset (HeightOneSpectrum (𝓞 E)))
theorem mem_ringKer {g : G E Ω} : g ∈ ringKer c l Q ↔ ∀ K, IsRingKer c l Q K → g ∈ K := Subgroup.mem_sInf
instance ringKer_normal : (ringKer c l Q).Normal :=
  ⟨fun g hg h => (mem_ringKer c l Q).2 fun K hK => by
    have := (mem_ringKer c l Q).1 hg K hK
    obtain ⟨B, _, _, φ, -, -, -, -, rfl⟩ := hK
    exact φ.normal_ker.conj_mem g this h⟩
def RingClass : Type := G E Ω ⧸ ringKer c l Q
instance : CommGroup (RingClass c l Q) :=
  { (inferInstance : Group (G E Ω ⧸ ringKer c l Q)) with
    mul_comm := fun x y => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective (s := ringKer c l Q) x
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective (s := ringKer c l Q) y
      refine QuotientGroup.eq.2 ((mem_ringKer c l Q).2 ?_)
      rintro _ ⟨B, _, _, φ, -, -, -, -, rfl⟩
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, mul_comm (φ h), inv_mul_cancel] }
def art : G E Ω →* RingClass c l Q := QuotientGroup.mk' (ringKer c l Q)
theorem ker_art : (art c l Q).ker = ringKer c l Q := QuotientGroup.ker_mk' _
theorem ringKer_anti {Q Q' : Finset (HeightOneSpectrum (𝓞 E))} (h : Q' ⊆ Q) : ringKer c l Q ≤ ringKer c l Q' :=
  sInf_le_sInf fun _ ⟨B, i, j, φ, hB, ho, ha, hu, e⟩ =>
    ⟨B, i, j, φ, hB, ho, ha, fun v hv => hu v (hv.imp_left fun h1 h2 => h1 (h h2)), e⟩
def res (Q Q' : Finset (HeightOneSpectrum (𝓞 E))) (h : Q' ⊆ Q) : RingClass c l Q →* RingClass c l Q' :=
  QuotientGroup.lift (ringKer c l Q) (art c l Q') ((ringKer_anti c l h).trans (ker_art c l Q').ge)
end Galois
end GlobalTheory.RingCls
end


