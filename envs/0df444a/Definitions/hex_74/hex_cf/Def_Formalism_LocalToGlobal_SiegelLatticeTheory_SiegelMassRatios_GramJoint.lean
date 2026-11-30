-- Prove2me | Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T05:35:45.039087+00:00
-- url     : https://prove2.me/theorems/74cf6056-ec39-54c8-8a76-65aa1d8edff5
-- title:
--   Gram Joint
-- statement:
--   Definitions and structural lemmas for Gram Joint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/SiegelMassRatios/GramJoint.lean

import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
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
namespace Formalism.L2.SG.GramJoint
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S
section Defs
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
def pairVec (F : FlagG S r T) (F' : FlagG S r T') : Fin (r + 1) ⊕ Fin (r + 1) → S.V :=
  Sum.elim F.fvec F'.fvec
def gramFF (F : FlagG S r T) (F' : FlagG S r T') :
    Matrix (Fin (r + 1) ⊕ Fin (r + 1)) (Fin (r + 1) ⊕ Fin (r + 1)) E :=
  fun i j => brS S (pairVec F F' j) (pairVec F F' i)
end Defs
def TF {E : Type} [CommRing E] (r : ℕ) (T : E) : Matrix (Fin (r + 1)) (Fin (r + 1)) E :=
  Matrix.diagonal fun i => if i = Fin.last r then -T else 0
def Gmat {E : Type} [Field E] [StarRing E] {r : ℕ} (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (T T' : E) : E :=
  leadMinorE Z (r + 1) * star (leadMinorE Z (r + 1)) - T * T' * (leadMinorE Z r * star (leadMinorE Z r))
def GramBlocks : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (S : HSpace E) (r : ℕ) (T T' : E)
    (F : FlagG S r T) (F' : FlagG S r T'),
    gramFF F F' = Matrix.fromBlocks (TF r T) (Zhat F F') (Zhat F F')ᴴ (TF r T')
def GramDetFlag : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (S : HSpace E) (r : ℕ) (T T' : E)
    (F : FlagG S r T) (F' : FlagG S r T'),
    (gramFF F F').det = (-1) ^ (r + 1) * Gflag F F'
def GramIndep : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (S : HSpace E) (r : ℕ) (T T' : E)
    (F : FlagG S r T) (F' : FlagG S r T'), Gflag F F' ≠ 0 →
    LinearIndependent E (pairVec F F') ∧ F.Xplus ⊓ F'.Xplus = ⊥
def GNonnegAt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (S : HSpace E) (τ : E →+* ℂ),
    (∀ a, τ (star a) = starRingEnd ℂ (τ a)) → S.SigOK →
    ∀ (r T T' : ℕ), (S.sig τ).2 = r + 1 → 0 < T → 0 < T' →
    ∀ (F : FlagG S r (T : E)) (F' : FlagG S r (T' : E)), ∃ c : ℝ, 0 ≤ c ∧ τ (Gflag F F') = c
def DNeZeroAt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (S : HSpace E) (τ : E →+* ℂ),
    (∀ a, τ (star a) = starRingEnd ℂ (τ a)) → S.SigOK →
    ∀ (r T T' : ℕ), (S.sig τ).2 = r + 1 → 0 < T → 0 < T' →
    ∀ (F : FlagG S r (T : E)) (F' : FlagG S r (T' : E)), Gflag F F' ≠ 0 → Dl F F' (r + 1) ≠ 0
def GmatScale : Prop :=
  ∀ (E : Type) [Field E] [StarRing E] (r : ℕ) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (T T' : E)
    (c c' : Fin (r + 1) → E), c (Fin.last r) = 1 → c' (Fin.last r) = 1 →
    Gmat (Matrix.diagonal (fun a => star (c a)) * Z * Matrix.diagonal c') T T' =
      (∏ a : Fin r, star (c a.castSucc) * c' a.castSucc) *
        star (∏ a : Fin r, star (c a.castSucc) * c' a.castSucc) * Gmat Z T T'
section Record
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Lat
def GtermGram (D : D7) : Prop :=
  ∀ (X : TermTie D) (u u' : D.what₂.Word) (t : D.s.Term u u'),
    algebraMap D.host.F D.host.E (D.s.Gterm t) =
      (-1) ^ (D.R.rS + 1) * (gramFF (X.fl t).fl (X.fl' t).fl).det
def GtermJoint (D : D7) : Prop :=
  ∀ (X : TermTie D) (u u' : D.what₂.Word) (t : D.s.Term u u'), D.s.Gterm t ≠ 0 →
    Dr1 (X.fl t) (X.fl' t) ≠ 0 ∧ Xplus (X.fl t) ⊓ Xplus (X.fl' t) = ⊥
def GtermNonneg (D : D7) : Prop :=
  Nonempty (TermTie D) → ∀ (u u' : D.what₂.Word) (t : D.s.Term u u') (τ : D.host.E →+* ℂ),
    ∃ c : ℝ, 0 ≤ c ∧ τ (algebraMap D.host.F D.host.E (D.s.Gterm t)) = c
end Record
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
end Lemmas
section Record
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Lat
end Record
end Formalism.L2.SG.GramJoint


