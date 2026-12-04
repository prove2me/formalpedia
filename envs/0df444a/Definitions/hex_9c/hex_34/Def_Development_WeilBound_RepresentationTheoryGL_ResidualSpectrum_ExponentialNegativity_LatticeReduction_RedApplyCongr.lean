-- Prove2me | Definitions.hex_9c.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_LatticeReduction_RedApplyCongr
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_LatticeReduction_RedApplyCongr
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T16:45:07.172141+00:00
-- url     : https://prove2.me/theorems/9c349a69-ffb5-5de2-abc9-41d6df5d9030
-- title:
--   Red Apply Congr
-- statement:
--   Definitions and structural lemmas for Red Apply Congr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/LatticeReduction/RedApplyCongr.lean

import Definitions.hex_34.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_LatticeReduction_LatticeHeightZeroEq
import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_9a.hex_6a.Thm_Formalism_UG_P_tjcosets_ne_zero
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Module
open Formalism.UG Formalism.UG.P
namespace PositivityTheory.Rg.Rs.JLatOf
open PositivityTheory.Rg.Rs
def dgl {L : Type} [Field L] {N : ℕ} (f : Fin N → L) (hf : ∀ i, f i ≠ 0) : GL (Fin N) L :=
  ⟨diagonal f, diagonal fun i => (f i)⁻¹, by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hf i), by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (hf i)⟩
section Loc
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {ϖ : w.adicCompletion E}
abbrev Res (E : Type) [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) : Type :=
  IsLocalRing.ResidueField (Ov E w)
def dd (hϖ : IsUnifV E w ϖ) (N j : ℕ) : GL (Fin N) (w.adicCompletion E) := tjcosets_dG N j ϖ (tjcosets_ne_zero w ϖ hϖ)
open Classical in

def vv (hϖ : IsUnifV E w ϖ) {V : Type} [AddCommGroup V] [Module ℂ V] (N : ℕ)
    (ρ : Representation ℂ (GL (Fin N) (w.adicCompletion E)) V) (x : V) (M : Submodule (Res E w) (Fin N → Res E w)) : V :=
  if h : ∃ γ : GLint (Fin N) (Ov E w), gmap (tjcosets_red (Ov E w) N γ) (Mj (Res E w) N (N - finrank (Res E w) M)) = M
  then ρ ((h.choose : GL (Fin N) (w.adicCompletion E)) * dd hϖ N (N - finrank (Res E w) M)) x else 0
end Loc
end PositivityTheory.Rg.Rs.JLatOf
namespace PositivityTheory.Rg.Rs
open JLatOf
end PositivityTheory.Rg.Rs
end


