-- Prove2me | Definitions.hex_32.hex_4d.Def_P2M_Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_lift_levelP_alt__5bbeee27cb21a42c
-- name    : P2M_Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_lift_levelP_alt__5bbeee27cb21a42c
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-30T15:50:45.545358+00:00
-- url     : https://prove2.me/theorems/324d4895-3e7d-584c-a0ac-33cfa849d0b7
-- title:
--   lift level P alt₂
-- statement:
--   Definitions and structural lemmas for lift level P alt₂, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaBound/lift_levelP_alt₂.lean

import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.LFun GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.JacquetShalikaLocal
def lift_levelP_alt₂ : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)),
  qF (w.adicCompletion E) = Ideal.absNorm w.asIdeal ∧ ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) (w.adicCompletion E)) V) (v : V) (z : Fin n → ℂˣ),
    IsSatVecGL w ρ v (Finset.univ.val.map z) → Heig ρ v z
def G1 : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (π : CuspSub E a),
  (CG.mk π).IsUnitary → ∀ w : HeightOneSpectrum (𝓞 E), ∃ B, Unit' (π.locRep w) B
def G2 : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (π : CuspSub E a)
  (w : HeightOneSpectrum (𝓞 E)) (B : Multiset ℂˣ), HasSatGL w (π.locRep w) B → ∀ l : π.V →ₗ[ℂ] ℂ, l ≠ 0 →
    ∃ v g, IsSatVecGL w (π.locRep w) v B ∧ l (π.locRep w g v) ≠ 0
def G3 : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (π : CuspSub E a)
  (w : HeightOneSpectrum (𝓞 E)), Smooth (π.locRep w)
def G4 : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a → ∀ (π : CuspSub E a)
  (w : HeightOneSpectrum (𝓞 E)), ∃ ψ, PsiOK ψ ∧ ∃ l : π.V →ₗ[ℂ] ℂ, l ≠ 0 ∧ Whit (π.locRep w) ψ l
end PositivityTheory.JacquetShalikaLocal
end


