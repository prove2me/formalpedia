-- Prove2me | Definitions.hex_64.hex_71.Def_Formalism_LocalToGlobal_Columns_TiedHDisc
-- name    : Formalism_LocalToGlobal_Columns_TiedHDisc
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T05:50:29.563726+00:00
-- url     : https://prove2.me/theorems/647182e4-fb99-5e1e-99d0-23ef2adfe25a
-- title:
--   Tied HDisc
-- statement:
--   Definitions and structural lemmas for Tied HDisc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedHDisc.lean

import Definitions.hex_30.hex_59.Def_Formalism_LocalToGlobal_Columns_HermitianFormLastCoordinateUniformizerVectorSelf
import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Crt
variable {E : Type} [Field E] [NumberField E] [StarRing E] {ST : Finset (Pl E)} {π : 𝓞 E} {T : ℕ}
def hd_fam (ST : Finset (Pl E)) : ST ⊕ ST → Ideal (𝓞 E) :=
  Sum.elim (fun P => P.1.asIdeal) (fun P => (conjPrime₂ P.1).asIdeal)
def hd_red (ST : Finset (Pl E)) :
    𝓞 E →ₗ[𝓞 E] ((∀ P : ST, 𝓞 E ⧸ P.1.asIdeal) × (∀ P : ST, 𝓞 E ⧸ (conjPrime₂ P.1).asIdeal)) :=
  LinearMap.prod (LinearMap.pi fun P : ST => Submodule.mkQ P.1.asIdeal)
    (LinearMap.pi fun P : ST => Submodule.mkQ (conjPrime₂ P.1).asIdeal)
end Crt
section Tr
variable {R M M' : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
end Tr
section Rec
variable {d : ColDat} (a : ColArgs d)
end Rec
end Formalism.L2.Col


