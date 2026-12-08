-- Prove2me | Definitions.hex_81.hex_a0.Def_NoisyStorageOT_Protocol2
-- name    : NoisyStorageOT_Protocol2
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:56.804317+00:00
-- url     : https://prove2.me/theorems/81a0ccd8-2dc6-5364-99cd-938c44a67297
-- title:
--   The security state of the noise-protected Protocol 2 on the $m$ remaining qubits, with the syndromes $\mathrm{syn}(X|_{I_+})$, $\mathrm{syn}(X|_{I_\times})$
-- statement:
--   This is the setting of Eq. (6), the paper's simplification on p. 6 ("for simplicity assume that $m_b=m/2$ … we restrict ourselves to the set of remaining qubits"). The analysis runs on the $m$ remaining qubits. $X\in\{0,1\}^m$, $\Theta\in\{+,\times\}^m$ and $F_+,F_\times\in\mathcal F$ are independent and uniform, and the attack is a product $S=\bigotimes_{i=1}^mS_i$, exactly as in Protocol 1.
--
--   In addition, Bob holds the two syndromes that Alice sends in Step 5:
--
--   - $D_{\bar C'}=\mathrm{syn}_\theta(X|_{I_{\bar C'}})$, an arbitrary function of $\theta$ and the zero-padded $X|_{I_{\bar C'}}$ with values in $\{0,1\}^k$;
--   - $D_{C'}$, an arbitrary function of $\theta$ and $X|_{I_{C'}}$ with values in $\{0,1\}^{k'}$.
--
--   $\delta_{sec}$ for Protocol 2 is $d(S_{\bar C'}|S_{C'}C',D_+,D_\times,\rho_B)$.
--
--   **Formalization Note.** A syndrome depends on $\theta$ through the code length $m_b=|I_b|$. A syndrome shorter than $k$ bits is padded. The erasures, the abort test of Step 5 and the $O(\sqrt n)$ fluctuations of $m_b$ are outside this setting, as in the paper's analysis.
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Protocol 2, p. 5, and Sec. III (iii), p. 6

import Mathlib
import Definitions.hex_d4.hex_9f.Def_NoisyStorageOT_Protocol1

/-!
# The security state of the noise-protected Protocol 2 (setting of Eq. (6))

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3, pp. 5-6.

Protocol 2, Step 5: "At time `t = n + T`, Alice sends `I_+, I_×, F_+, F_×`, and the syndromes
`syn(X|_{I_+})` and `syn(X|_{I_×})` according to codes of appropriate length `m_b` to Bob. Alice
outputs `S_+ = F_+(X|_{I_+})` and `S_× = F_×(X|_{I_×})`."

Sec. III (iii), p. 6: "Let us for simplicity assume that `m_b = m/2` … We now follow through the
same analysis, where we restrict ourselves to the set of remaining qubits. … we now have to
condition on the additional information `syn(X|_{I_{C̄′}})` which is `m h(p_error)/2` bits long."

Setting (the paper's simplification). The analysis runs on the `m` remaining qubits, with
`X ∈_R {0,1}^m`, `Θ ∈_R {+,×}^m`, `F_+, F_× ∈_R 𝓕` independent and a product attack
`S = ⊗_{i=1}^m S_i`, exactly as in Protocol 1. In addition Bob holds the two syndromes: the
syndrome of `X|_{I_{C̄′}}` is an arbitrary function `synBar θ` of the padded restriction
`pad(X|_{I_{C̄′}})` with values in `{0,1}^k`, and the syndrome of `X|_{I_{C′}}` an arbitrary function
`synC θ` of `pad(X|_{I_{C′}})` with values in `{0,1}^{k′}` (a syndrome depends on the basis string
through the code length `m_b`). A shorter syndrome is padded to `k` bits. Erasures, the abort test
and the `O(√n)` fluctuations of `m_b` are outside this setting, as in the paper.
-/

open Matrix
open scoped Kronecker ComplexOrder

-- Bob's register is a product of seven types; its `DecidableEq` instance needs a larger search.
set_option synthInstance.maxSize 2048

namespace NoisyStorageOT

/-- **The security cq-state of Protocol 2 on the `m` remaining qubits.** As `secState`, with Bob
additionally holding `D_{C̄′} = synBar θ (pad(X|_{I_{C̄′}}))` and
`D_{C′} = synC θ (pad(X|_{I_{C′}}))`. -/
noncomputable def secStateSyn {m ℓ k k' : ℕ} (𝓕 : Finset (Hash m ℓ)) {d : Fin m → ℕ}
    (S : (i : Fin m) → WildeQIT.QChannel (Fin 2) (Fin (d i)))
    (synBar : (Fin m → Basis) → (Fin m → Bool) → (Fin k → Bool))
    (synC : (Fin m → Basis) → (Fin m → Bool) → (Fin k' → Bool)) :
    (Fin ℓ → Bool) →
      Matrix (((Fin ℓ → Bool) × (Fin m → Basis) × ↥𝓕 × ↥𝓕 × (Fin k → Bool) × (Fin k' → Bool)) ×
          ((i : Fin m) → Fin (d i)))
        (((Fin ℓ → Bool) × (Fin m → Basis) × ↥𝓕 × ↥𝓕 × (Fin k → Bool) × (Fin k' → Bool)) ×
          ((i : Fin m) → Fin (d i))) ℂ :=
  cqOfEnsemble (Ω := (Fin m → Bool) × (Fin m → Basis) × ↥𝓕 × ↥𝓕)
    (fun _ => 1 / ((2 : ℝ) ^ m * (2 : ℝ) ^ m * (𝓕.card : ℝ) ^ 2))
    (fun ω => (hashFor ω.2.2.1 ω.2.2.2 (choiceC' S).other : Hash m ℓ)
      (restrictPad ω.1 (indexSet ω.2.1 (choiceC' S).other)))
    (fun ω => ((hashFor ω.2.2.1 ω.2.2.2 (choiceC' S) : Hash m ℓ)
      (restrictPad ω.1 (indexSet ω.2.1 (choiceC' S))), ω.2.1, ω.2.2.1, ω.2.2.2,
      synBar ω.2.1 (restrictPad ω.1 (indexSet ω.2.1 (choiceC' S).other)),
      synC ω.2.1 (restrictPad ω.1 (indexSet ω.2.1 (choiceC' S)))))
    (fun ω => bobState S ω.1 ω.2.1)

/-- **`δ_sec` for Protocol 2 (p. 6):** `d(S_{C̄′} | S_{C′} C′, syn(X|_{I_+}), syn(X|_{I_×}), ρ_B)`
on the `m` remaining qubits. -/
noncomputable def deltaSecSyn {m ℓ k k' : ℕ} (𝓕 : Finset (Hash m ℓ)) {d : Fin m → ℕ}
    (S : (i : Fin m) → WildeQIT.QChannel (Fin 2) (Fin (d i)))
    (synBar : (Fin m → Basis) → (Fin m → Bool) → (Fin k → Bool))
    (synC : (Fin m → Basis) → (Fin m → Bool) → (Fin k' → Bool)) : ℝ :=
  nonUniformity (secStateSyn 𝓕 S synBar synC)

end NoisyStorageOT


