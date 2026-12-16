-- Prove2me | Definitions.hex_bc.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DegFlFlagMapRenamePerm
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DegFlFlagMapRenamePerm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:20:46.893679+00:00
-- url     : https://prove2.me/theorems/bc55761c-b3d8-5c94-9b33-9c361acc1a32
-- title:
--   Deg Fl Flag Map Rename Perm
-- statement:
--   Definitions and structural lemmas for Deg Fl Flag Map Rename Perm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DegFlFlagMapRenamePerm.lean

import Definitions.hex_a2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchubGamApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
noncomputable section
namespace GlobalTheory.Schubert
end GlobalTheory.Schubert
namespace GlobalTheory.Schubert
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def flagPerm {H : Host E} (Dw : Datum H) (w : ∀ τ, Equiv.Perm (Fin (Dw.mult τ))) (τ : GlobalTheory.AllWt.Psi H) :
    Equiv.Perm (Fin (Dw.p + Dw.q)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr
    ((finCongr (GlobalTheory.PointChern.mult_of_mem Dw τ.2)).permCongr (w τ.1))
    (Fin.revPerm.permCongr ((finCongr (GlobalTheory.PointChern.mult_of_not_mem Dw (GlobalTheory.AllWt.conj_not_mem τ))).permCongr
      (w (conjEmb τ.1)))))
end GlobalTheory.Schubert
namespace GlobalTheory.Schubert
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.Schubert
namespace GlobalTheory.Schubert
end GlobalTheory.Schubert


