-- Prove2me | Definitions.hex_ad.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_GaloisGenerators_IsGalGen
-- name    : Development_WeilBound_RepresentationTheoryGL_TwistedFactors_GaloisGenerators_IsGalGen
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T16:11:34.350795+00:00
-- url     : https://prove2.me/theorems/ad5fde5c-d55c-5fd8-b443-d22dcf822579
-- title:
--   Is Gal Gen
-- statement:
--   Definitions and structural lemmas for Is Gal Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TwistedFactors/GaloisGenerators/IsGalGen.lean

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep PositivityTheory.RgJS
namespace PositivityTheory.Rg.Tf.ChR
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def Over (w : HeightOneSpectrum (𝓞 E)) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal
def HasDeg (w : HeightOneSpectrum (𝓞 E)) (v : HeightOneSpectrum (𝓞 F)) (f : ℕ) : Prop :=
  Over w v ∧ Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ^ f
def Above (S : Finset (HeightOneSpectrum (𝓞 F))) (T : Finset (HeightOneSpectrum (𝓞 E))) : Prop :=
  ∀ w v, Over w v → (w ∈ T ↔ v ∈ S)
def BCFam {S : Finset (HeightOneSpectrum (𝓞 F))} {T : Finset (HeightOneSpectrum (𝓞 E))} {n : ℕ}
    (α : Off F S → Fin n → ℂˣ) (A : Off E T → Fin n → ℂˣ) : Prop :=
  ∀ (w : Off E T) (v : Off F S) (f : ℕ), HasDeg w.1 v.1 f →
    Finset.univ.val.map (A w) = Finset.univ.val.map fun a => α v a ^ f
def IsGalGen (E : Type) [Field E] [NumberField E] [Algebra F E] (l : ℕ) (η : HChar F) : Prop :=
  η ≠ 1 ∧ η ^ l = 1 ∧ ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, η.UnrAt v ∧
    ∀ w : HeightOneSpectrum (𝓞 E), Over w v → (HasDeg w v 1 ↔ η.val v = 1)
variable [IsTotallyComplex F] [IsTotallyComplex E]
def BCSat {n : ℕ} (π : CG F n) (w : HeightOneSpectrum (𝓞 E)) (C : Multiset ℂˣ) : Prop :=
  ∃ (v : HeightOneSpectrum (𝓞 F)) (f : ℕ) (B : Multiset ℂˣ), HasDeg w v f ∧ π.HasSat v B ∧ C = B.map (· ^ f)
def IsWL {n : ℕ} (π : CG F n) {ι : Type} [Fintype ι] {m : ι → ℕ} (Ps : ∀ i, CG E (m i)) : Prop :=
  ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, ∃ (C : Multiset ℂˣ) (B : ι → Multiset ℂˣ),
    BCSat π w C ∧ (∀ i, (Ps i).HasSat w (B i)) ∧ ∑ i, B i = C
def IsIso {n : ℕ} (P : CG E n) {ι : Type} [Fintype ι] {m : ι → ℕ} (Ps : ∀ i, CG E (m i)) : Prop :=
  ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, ∃ (C : Multiset ℂˣ) (B : ι → Multiset ℂˣ),
    P.HasSat w C ∧ (∀ i, (Ps i).HasSat w (B i)) ∧ ∑ i, B i = C
variable (E) in

def SameBC {n : ℕ} (π π' : CG F n) : Prop :=
  ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, ∃ C : Multiset ℂˣ, BCSat π w C ∧ BCSat π' w C
end PositivityTheory.Rg.Tf.ChR


