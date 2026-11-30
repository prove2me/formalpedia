-- Prove2me | Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LaTwTranspose
-- name    : Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LaTwTranspose
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:00:50.385053+00:00
-- url     : https://prove2.me/theorems/63baafee-3765-5440-b842-8cea114508ab
-- title:
--   La Tw Transpose
-- statement:
--   Definitions and structural lemmas for La Tw Transpose, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/LaTwTranspose.lean

import Definitions.hex_cd.hex_53.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_MemNablaLTwLetter
import Definitions.hex_86.hex_c1.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_MatQTwDet
import Definitions.hex_e6.hex_45.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_EdgeLatOfG
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_86.hex_5f.Thm_Formalism_MainNotions_G_LatticeSystems_la_tw_det
import Theorems.hex_db.hex_3b.Thm_Formalism_MainNotions_G_LatticeSystems_lb_D_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
open Formalism.MainNotions.G.LatticeSystems (la_tw lb_D la_tw_det lb_D_det)
section Gen
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
  {S : Type} [Fintype S] [DecidableEq S]
def VS (Kf : Type) [Field Kf] (m : ℕ) (vec : S → Bool) (d : S → ℕ) :
    Submodule Kf (MvPolynomial (S × (Fin (m + 1) × Fin (m + 1))) Kf) :=
  tensorLat Kf Kf fun s => dualWeyl Kf (m + 1) (m + 1) (nuOf (letterWt m (d s) (vec s)))
def thF (h : HidaSetting p n' W Qq O Kf ι σ j w) (m : ℕ) (vec : S → Bool)
    (hs : S → Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (F : MvPolynomial (S × Fin (m + 1)) (KK O)) :
    MvPolynomial (S × (Fin (m + 1) × Fin (m + 1))) Kf :=
  Th0 Kf m vec (Lin (fun x => Aa (vec x) (hs x)⁻¹) (map (kapR h) F))
def Avec (vec : S → Bool) (d : S → ℕ) : ℕ := ∑ x, if vec x then d x else 0
variable [Fact p.Prime]
def Mx (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (w : O) (φ : WF p n' ≃+* W) (r : ℕ) {m : ℕ} (pos : S → Fin n')
    (hmat : Matrix (Fin (m + 1)) (Fin (m + 1)) Qq) (g : Matrix (Fin (m + 1)) (Fin (m + 1)) (WF p n')) (x : S) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) Kf :=
  la_tw ι σ (pos x).val (hmat * ((matQ φ g)⁻¹).transpose) * lb_D (m + 1) r (algebraMap O Kf w)
end Gen
end Formalism.L2.G.Model


