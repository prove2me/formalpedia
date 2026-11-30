-- Prove2me | Definitions.hex_d3.hex_a3.Def_Formalism_LocalToGlobal_HermitianColumns_CompletionIntegersIff
-- name    : Formalism_LocalToGlobal_HermitianColumns_CompletionIntegersIff
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T19:00:52.095265+00:00
-- url     : https://prove2.me/theorems/d3a3a823-84ac-440b-b2f0-713366d17293
-- title:
--   Completion Integers Iff
-- statement:
--   Definitions and structural lemmas for Completion Integers Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianColumns/CompletionIntegersIff.lean

import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
namespace Formalism.L2.Herm
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι : Type} [Fintype ι] {hc : ι → HCParam R} {C : ColumnChain R ι hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
def awayFrom₂ (L : ColLevel R F E sp gp C A clsLat) (p : ℕ) : Subgroup (GL (Fin R.k) (E ⊗[F] Af F)) :=
  UPts sp.cm.sig sp.gram0 (Af F) ⊓
    ⨅ (v : HeightOneSpectrum (𝓞 F)) (_ : ((p : ℕ) : 𝓞 F) ∉ v.asIdeal), (L.Uloc v).comap (bc (prV (E := E) v))
structure GLevTie (L : ColLevel R F E sp gp C A clsLat) {p : ℕ} (G : Formalism.MainNotions.G.GAtP p) where

  rk : G.P.m + 1 = R.k

  pl : Fin G.P.nV ≃ {v : HeightOneSpectrum (𝓞 F) // ((p : ℕ) : 𝓞 F) ∈ v.asIdeal}

  eQ : ∀ (v : Fin G.P.nV) (w : HeightOneSpectrum (𝓞 F)), (pl v).1 = w → G.P.Qq v ≃+* w.adicCompletion F
  completion_integers_iff : ∀ v w (h : (pl v).1 = w) (x : G.P.Qq v),
    x ∈ Set.range (algebraMap (G.P.W v) (G.P.Qq v)) ↔ eQ v w h x ∈ w.adicCompletionIntegers F

  spl : ∀ w : HeightOneSpectrum (𝓞 F), ((p : ℕ) : 𝓞 F) ∈ w.asIdeal →
    E ⊗[F] w.adicCompletion F ≃+* w.adicCompletion F × w.adicCompletion F
  spl_sig : ∀ w h x, spl w h (sigR sp.cm.sig (w.adicCompletion F) x) = swapR _ (spl w h x)

  spl_alg : ∀ w h (a : w.adicCompletion F), spl w h ((1 : E) ⊗ₜ[F] a) = (a, a)

  fr : ∀ w : HeightOneSpectrum (𝓞 F), ((p : ℕ) : 𝓞 F) ∈ w.asIdeal → GL (Fin R.k) (w.adicCompletion F)
  fr_lat : ∀ w h (t : Fin R.k → w.adicCompletion F),
    (∃ x ∈ locL w L.Lb, ∀ a, (spl w h (x a)).1 = t a) ↔
      ∀ a, (((fr w h)⁻¹ : GL (Fin R.k) (w.adicCompletion F)) :
        Matrix (Fin R.k) (Fin R.k) (w.adicCompletion F)).mulVec t a ∈ w.adicCompletionIntegers F

  yG : G.comp → UPts sp.cm.sig sp.gram0 (Af F)
  yG_p : ∀ i (w : HeightOneSpectrum (𝓞 F)), ((p : ℕ) : 𝓞 F) ∈ w.asIdeal →
    bc (prV (E := E) w) (yG i : GL (Fin R.k) (E ⊗[F] Af F)) = 1
  yG_bij : Function.Bijective (fun i : G.comp =>
    (Quotient.mk'' (yG i) : ClassSet
      ((ratPts sp.cm.sig sp.gram0 (Af F)).subgroupOf (UPts sp.cm.sig sp.gram0 (Af F)))
      ((awayFrom₂ L p).subgroupOf (UPts sp.cm.sig sp.gram0 (Af F)))))

  gamI : ∀ i, (G.lev i).Γ →* UJ (sp.cm.sig : E →+* E) sp.gram0
  gamI_inj : ∀ i, Function.Injective (gamI i)
  gamI_range : ∀ i (γ : UJ (sp.cm.sig : E →+* E) sp.gram0), γ ∈ (gamI i).range ↔
    bc (inclE (F := F) (Af F)) (γ : GL (Fin R.k) E) ∈
      (awayFrom₂ L p).map (MulAut.conj (yG i : GL (Fin R.k) (E ⊗[F] Af F))).toMonoidHom

  act_eq : ∀ i v w (h : (pl v).1 = w) (hw : ((p : ℕ) : 𝓞 F) ∈ w.asIdeal) (γ : (G.lev i).Γ)
    (a b : Fin (G.P.m + 1)) (a' b' : Fin R.k), (a : ℕ) = a' → (b : ℕ) = b' →
    eQ v w h (((G.lev i).act v γ : GL (Fin (G.P.m + 1)) (G.P.Qq v)) a b) =
      (((fr w hw)⁻¹ * bc ((RingHom.fst _ _).comp (spl w hw).toRingHom)
        (bc (inclE (F := F) (w.adicCompletion F)) (gamI i γ : GL (Fin R.k) E)) * fr w hw :
          GL (Fin R.k) (w.adicCompletion F)) : Matrix (Fin R.k) (Fin R.k) (w.adicCompletion F)) a' b'
end Formalism.L2.Herm
end


