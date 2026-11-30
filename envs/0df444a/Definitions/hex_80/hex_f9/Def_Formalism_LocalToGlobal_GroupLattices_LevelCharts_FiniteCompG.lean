-- Prove2me | Definitions.hex_80.hex_f9.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteCompG
-- name    : Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteCompG
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:30:18.453042+00:00
-- url     : https://prove2.me/theorems/80f97939-4293-513d-b91e-23ad988e3e95
-- title:
--   Finite Comp G
-- statement:
--   Definitions and structural lemmas for Finite Comp G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/FiniteCompG.lean

import Definitions.hex_c9.hex_ee.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_IdemMulCompl
import Definitions.hex_83.hex_ad.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_FiniteClassSetOfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
namespace Formalism.L2.G
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
  (σE : E →ₐ[F] E) (J : Matrix (Fin N) (Fin N) E)
  (Uloc : ∀ v : HeightOneSpectrum (𝓞 F), Subgroup (GL (Fin N) (E ⊗[F] v.adicCompletion F)))
def awayG (p : ℕ) : Subgroup (GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) :=
  UPts σE J (FiniteAdeleRing (𝓞 F) F) ⊓
    ⨅ (v : HeightOneSpectrum (𝓞 F)) (_ : ((p : ℕ) : 𝓞 F) ∉ v.asIdeal), (Uloc v).comap (bc (prV (E := E) v))
abbrev compG (p : ℕ) : Type := compC σE J (awayG σE J Uloc p)
def trivG (p : ℕ) (y : UPts σE J (FiniteAdeleRing (𝓞 F) F)) : UPts σE J (FiniteAdeleRing (𝓞 F) F) :=
  ⟨glue (epsP F p E) (isIdempotentElem_placeIdempotent F p E) ((y : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)), 1),
    glue_mem_UJ (epsP F p E) (isIdempotentElem_placeIdempotent F p E) _ (epsP_sig F p E σE) _ y.2 (Subgroup.one_mem _)⟩
def repG (p : ℕ) (i : compG σE J Uloc p) : UPts σE J (FiniteAdeleRing (𝓞 F) F) :=
  trivG σE J p (Quotient.out i)
section Col
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
end Col
end Formalism.L2.G


