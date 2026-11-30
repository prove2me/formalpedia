-- Prove2me | Definitions.hex_56.hex_96.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameExBor
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_FrameExBor
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T06:46:04.447192+00:00
-- url     : https://prove2.me/theorems/56966850-10e2-5c6c-bfcc-75c3c84231d5
-- title:
--   Frame Ex Bor
-- statement:
--   Definitions and structural lemmas for Frame Ex Bor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FrameExBor.lean

import Definitions.hex_49.hex_54.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameEx
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix
section Sums
end Sums
section Tri
variable {n : ℕ}
end Tri
section Per
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
open Classical in

def Ablk (X : Data E r) (b : Frame X.Ψ r) (τ' : E →+* ℂ) (i l : ℕ) : ℂ :=
  if h : τ' ∈ X.Ψ then
    (if h2 : X.p0 + i < r ∧ X.p0 + l < r then (mat b ⟨τ', h⟩)⁻¹ ⟨X.p0 + i, h2.1⟩ ⟨X.p0 + l, h2.2⟩ else 0)
  else if h' : conjEmb τ' ∈ X.Ψ then
    (if h2 : X.p0 - 1 - l < r ∧ X.p0 - 1 - i < r then
      mat b ⟨conjEmb τ', h'⟩ ⟨X.p0 - 1 - l, h2.1⟩ ⟨X.p0 - 1 - i, h2.2⟩ else 0)
  else if i = l then 1 else 0
end Per
section Main
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ} {g : ℕ}
  {e : Fin g ≃ Σ τ : E →+* ℂ, Fin (Dw.mult τ)}
  {F : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) (fun j => relab c σ (e j).1)}
  {M : ModelsOf F r}
variable (M) in

def AM (k : Fin F.n) (b : Frame (M.X k).Ψ r) : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) ℂ :=
  fun τ i l => Ablk (M.X k) b (relab c σ τ) i l
end Main
end Formalism.L2.Pj


