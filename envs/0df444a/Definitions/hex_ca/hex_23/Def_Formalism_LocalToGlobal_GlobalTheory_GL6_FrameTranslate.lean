-- Prove2me | Definitions.hex_ca.hex_23.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrameTranslate
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL6_FrameTranslate
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T08:31:47.513053+00:00
-- url     : https://prove2.me/theorems/ca2366ef-21c1-4ae9-b082-f3d74d99a3fe
-- title:
--   Frame Translate
-- statement:
--   Definitions and structural lemmas for Frame Translate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/FrameTranslate.lean

import Definitions.hex_95.hex_61.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfFrobeniusSimilitude
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {ι : Type} [Fintype ι]
end Gen
section Fill
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {ι : Type} [Fintype ι]
def RndStabTriv (S : StepLevel F E σ J T f bad) (x0 : UPts σ J (FiniteAdeleRing (𝓞 F) F)) : Prop :=
  ∀ δ : GL (Fin n) E, δ ∈ UJ (σ : E →+* E) J → ∀ κ : S.U,
    bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) δ * x0.1 = x0.1 * κ.1 → δ = 1
open Classical in

def rndFillG (S : StepLevel F E σ J T f bad) (emb : ι → E →+* ℂ) (hc : ∀ τ x, emb τ (σ x) = starRingEnd ℂ (emb τ x))
    (x0 : UPts σ J (FiniteAdeleRing (𝓞 F) F)) (h : Frames (gramC J emb) → ℂ) :
    UPts σ J (FiniteAdeleRing (𝓞 F) F) → Frames (gramC J emb) → ℂ := fun x y =>
  if hx : ∃ p : {γ : GL (Fin n) E // γ ∈ UJ (σ : E →+* E) J} × S.U,
      x.1 = bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) p.1.1 * x0.1 * p.2.1 then
    (S.chi (Classical.choose hx).2 : ℂ) *
      h (frameTranslate emb hc (Classical.choose hx).1.1⁻¹ ((UJ (σ : E →+* E) J).inv_mem (Classical.choose hx).1.2) y)
  else 0
end Fill
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases


